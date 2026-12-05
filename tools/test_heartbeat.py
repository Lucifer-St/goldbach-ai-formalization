"""离线验证报备协议和前台作业生命周期，不向官方报备测试任务。"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import heartbeat as hb


class FakeDesk:
    class DeskRefusal(SystemExit):
        def __init__(self, reason, **details):
            self.status = 409
            self.reason = reason
            self.details = details

    def __init__(self):
        self.lease = None
        self.gap = None
        self.calls = []
        self.fail_once = False
        self.deny = False

    def load_cached_contributor_pass(self, handle):
        return "offline-test-pass"

    def desk(self, op, body, **kwargs):
        self.calls.append((op, body.copy()))
        if self.deny:
            raise self.DeskRefusal("task_closed")
        if self.fail_once:
            self.fail_once = False
            raise TimeoutError()
        if op == "display-renew":
            if body["lease_id"] != self.lease:
                raise self.DeskRefusal("display_lease_inactive")
        elif op == "display-register":
            if self.lease and body["gap"] != self.gap:
                raise self.DeskRefusal("already_reporting", lease_id=self.lease, desk="goldbach", gap=self.gap)
            self.lease = self.lease or 1
            self.gap = body["gap"]
        elif op == "display-switch":
            assert body["lease_id"] == self.lease
            self.gap, self.lease = body["gap"], self.lease + 1
        else:
            raise AssertionError(op)
        return {"lease_id": self.lease, "elapsed_seconds": 0, "credited_now": 0,
                "heartbeat_bonus_points": 0, "private_extra": "offline-test-pass"}


class HeartbeatTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.api = FakeDesk()
        self.current = hb.Presence(self.api, self.dir, "L-one")

    def test_owned_switch_and_foreign_conflict(self):
        self.current.beat(self.api.desk)
        other = hb.Presence(self.api, self.dir, "L-two")
        other.beat(self.api.desk)
        self.assertEqual(self.api.calls[-1], ("display-switch", {"gap": "L-two", "lease_id": 1}))
        self.api.gap, self.api.lease = "L-elsewhere", 99
        with self.assertRaises(self.api.DeskRefusal):
            hb.Presence(self.api, self.dir, "L-three").beat(self.api.desk)
        self.assertEqual(self.api.gap, "L-elsewhere")

    def test_expired_lease_registers_again(self):
        self.current.beat(self.api.desk)
        self.api.lease = None
        self.current.beat(self.api.desk)
        self.assertEqual([c[0] for c in self.api.calls], ["display-register", "display-renew", "display-register"])

    def test_seat_released(self):
        with hb.seat(self.dir) as first, hb.seat(self.dir) as second:
            self.assertTrue(first)
            self.assertFalse(second)
        with hb.seat(self.dir) as again:
            self.assertTrue(again)

    def run_worker(self, seconds, login="Lucifer-St"):
        args = ["run", "L-example", "--", sys.executable, "-c",
                "import time,sys;time.sleep(float(sys.argv[1]));sys.exit(7 if sys.argv[2]=='a b' else 8)",
                str(seconds), "a b"]
        with patch.object(hb, "STATE", self.dir), patch.object(hb, "official_client", return_value=self.api), \
                patch.object(subprocess, "check_output", return_value=login), patch.object(hb, "PERIOD", 0.05):
            return hb.main(args)

    def test_real_child_retry_exit_and_receipts(self):
        self.api.fail_once = True
        self.assertEqual(self.run_worker(2.3), 7)
        ops = [op for op,_ in self.api.calls]
        self.assertEqual(ops[:2], ["display-register", "display-register"])
        self.assertIn("display-renew", ops)
        received = (self.dir/"receipts.jsonl").read_text(encoding="utf-8")
        self.assertNotIn("offline-test-pass", received)
        self.assertEqual(json.loads(received.splitlines()[-1])["gap"], "L-example")
        with hb.seat(self.dir) as available:
            self.assertTrue(available)

    def test_closed_task_and_wrong_account_leave_worker_intact(self):
        self.api.deny = True
        self.assertEqual(self.run_worker(0.2), 7)
        self.assertEqual(len(self.api.calls), 1)
        self.assertEqual(self.run_worker(0.2, "other"), 7)
        self.assertEqual(len(self.api.calls), 1)


if __name__ == "__main__":
    unittest.main()
