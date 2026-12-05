import io
import json
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

import zhankuang as board


class BoardTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.watch = self.root / "watch.txt"
        self.line = "task-A  receipt=receipt.json  原登记：未领取"
        self.watch.write_text(self.line + "\n", encoding="utf-8")
        self.open_task = dict(id="task-A", proved=False, resolved=False, claims_closed=False,
                              active_claims=0, pending_verifications=0, points=0)

    def receipt(self, state="error", **overrides):
        data = dict(gap="task-A", handle=board.HANDLE, state=state, kind="prove", run_id=123)
        data.update(overrides)
        (self.root / "receipt.json").write_text(json.dumps(data), encoding="utf-8")

    def run_board(self, reply):
        output = io.StringIO()
        with patch.object(board, "ROOT", self.root), patch.object(board, "WATCH", self.watch), \
                patch.object(board, "score_line", return_value="榜单"), \
                patch.object(board, "get", side_effect=reply), redirect_stdout(output):
            board.main()
        return output.getvalue()

    def test_closed_public_and_failed_own_run_archive_once(self):
        self.receipt()
        self.watch.write_bytes(("\ufeff# 题单\r\n" + self.line + "\r\n").encode())
        result = self.run_board(lambda *a, **kw: dict(self.open_task, proved=True))
        saved = self.watch.read_bytes()
        self.assertIn("公共题已证；本人回执 prove error，run 123", result)
        self.assertNotIn("未领取", result)
        self.assertTrue(saved.startswith("\ufeff# 题单\r\n# 已归档 ".encode()))
        self.assertTrue(saved.endswith((self.line + "\r\n").encode()))
        self.assertIn("lemma=task-A", saved.decode())
        later = self.run_board(AssertionError("归档后不应再查此题"))
        self.assertIn("没有登记", later)
        self.assertIn("本人回执 prove error", later)
        self.assertEqual(saved, self.watch.read_bytes())

    def test_only_confirmed_own_proof_or_refutation_can_finish_an_open_task(self):
        for kind, state, verdict, archived in [
                ("prove", "rejected", "REJECTED", False), ("prove", "released", None, False),
                ("prove", "error", None, False), ("prove", "expired", None, False), ("cut", "accepted", "ACCEPTED", False),
                ("prove", "accepted", None, False), ("refute", "accepted", "ACCEPTED", True),
                ("prove", "accepted", "ACCEPTED", True)]:
            with self.subTest(kind=kind, state=state, verdict=verdict):
                self.watch.write_text(self.line, encoding="utf-8")
                self.receipt(state, kind=kind, verdict=verdict)
                result = self.run_board(lambda *a, **kw: self.open_task)
                self.assertIn(f"本人回执 {kind} {state}", result)
                self.assertIn("（0 分）", result)
                self.assertNotIn("未领取", result)
                self.assertEqual(self.watch.read_text(encoding="utf-8").startswith(board.ARCHIVED), archived)

    def test_public_close_during_own_queue_waits_for_result(self):
        self.receipt("checking")
        closed = dict(self.open_task, resolved=True)
        self.assertIn("待核本人回执", self.run_board(lambda *a, **kw: closed))
        self.assertTrue(self.watch.read_text(encoding="utf-8").startswith("task-A"))
        self.receipt("expired")
        self.assertIn("公共题结题", self.run_board(lambda *a, **kw: closed))
        self.assertTrue(self.watch.read_text(encoding="utf-8").startswith(board.ARCHIVED))

    def test_public_record_updates_pending_receipt_and_checks_parallel_submissions(self):
        head = "a" * 40
        closed = dict(self.open_task, resolved=True, latest={"run_id": 123})
        latest_result = dict(lemma_id="task-A", run_id=123, kind="prove", verdict="ACCEPTED",
                             run_attempt=2, head_sha=head)
        for private_run, changed, archived in [
                (123, {}, True), (None, {}, True), (None, {"head_sha": "b" * 40}, False),
                (123, {"lemma_id": "other"}, False), (123, {"kind": "cut"}, False),
                (123, {"run_id": 456}, False), (123, {"handle": "other"}, False),
                (123, {"verdict": "unknown"}, False), (123, {"run_attempt": None}, False)]:
            with self.subTest(private_run=private_run, changed=changed):
                self.watch.write_text(self.line, encoding="utf-8")
                self.receipt("checking" if private_run else "submitted", run_id=private_run, submission_id=head)
                records = [dict(latest_result, **changed), dict(latest_result, run_attempt=1, verdict="REJECTED")]
                if changed.get("run_id"):
                    records.pop()  # 没有本人 run 的记录
                def lookup(path, **params):
                    if path == "/task":
                        return closed
                    self.assertEqual((path, params), ("/records", {"before": "124-1", "view": "summary"}))
                    return {"results": records}
                text = self.run_board(lookup)
                self.assertEqual(self.watch.read_text(encoding="utf-8").startswith(board.ARCHIVED), archived)
                if archived:
                    self.assertIn("本人 prove ACCEPTED，run 123 第 2 次", text)
                    self.assertIn("/records?before=124-1", self.watch.read_text(encoding="utf-8"))
                else:
                    self.assertIn("待核本人回执", text)

    def test_rejected_public_record_on_open_task_stays_tracked(self):
        self.receipt("checking", run_attempt=1)
        records = [dict(lemma_id="task-A", run_id=123, kind="prove", verdict=v, run_attempt=n)
                   for n, v in [(2, "ACCEPTED"), (1, "REJECTED")]]
        result = self.run_board(lambda path, **kw: self.open_task if path == "/task" else {"results": records})
        self.assertIn("本人 prove REJECTED，run 123 第 1 次", result)
        self.assertEqual(self.watch.read_text(encoding="utf-8").strip(), self.line)

    def test_unknown_closed_to_claims_parent_final_and_other_account_do_not_end_watch(self):
        self.watch.write_text(self.line + " parent=parent-X", encoding="utf-8")
        self.receipt("accepted", handle="other", verdict="ACCEPTED")
        original = self.watch.read_bytes()
        for reply in (TimeoutError(), {"id": "other", "resolved": True}, {"id": "task-A"},
                      dict(self.open_task, claims_closed=True), dict(self.open_task, resolved="true")):
            with self.subTest(reply=reply):
                def lookup(path, lemma):
                    if lemma == "parent-X":
                        return dict(id=lemma, resolved=True)
                    if isinstance(reply, Exception):
                        raise reply
                    return reply
                result = self.run_board(lookup)
                self.assertIn("所引回执与本题或账号不符", result)
                self.assertNotIn("本人回执 prove accepted", result)
                self.assertEqual(original, self.watch.read_bytes())

    def test_concurrent_archives_merge_unchanged_rows_and_preserve_edits(self):
        self.watch.write_bytes(b"A new-note\r\nB\r\nC\r\nuser-added")
        with ThreadPoolExecutor(2) as executor:
            results = [executor.submit(board.archive_rows, self.watch, changes)
                       for changes in ({"A old-note": "old", "B": "verified B"}, {"C": "verified C"})]
            for future in results:
                future.result()
        expected = ("A new-note\r\n# 已归档 verified B ｜登记原文：B\r\n"
                    "# 已归档 verified C ｜登记原文：C\r\nuser-added")
        self.assertEqual(self.watch.read_bytes(), expected.encode())


if __name__ == "__main__":
    unittest.main()
