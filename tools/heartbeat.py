"""在指定的哥猜前台研究命令运行期间报备官方心跳。"""
import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "environment/goldbach-cli/goldbach.py"
CLI_SHA = "cdb288e1cbadc626316b57636c297a9196f198b49c34cf34349131a8cbf958f5"
ACCOUNT = "Lucifer-St"
PERIOD = 60
STATE = Path(os.environ.get("LOCALAPPDATA") or os.environ.get("XDG_STATE_HOME")
             or Path.home() / ".local/state") / "goldbach" / "heartbeat" / ACCOUNT.lower()


def note(message):
    print("[哥猜心跳] " + message, file=sys.stderr, flush=True)


def official_client():
    if hashlib.sha256(CLI.read_bytes()).hexdigest() != CLI_SHA:
        raise ValueError("官方客户端校验失败")
    spec = importlib.util.spec_from_file_location("goldbach_presence_client", CLI)
    api = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(api)
    if api.SITE != "https://www.goldbach.tech":
        raise ValueError("请检查官方客户端的站点配置")
    return api


@contextmanager
def seat(directory):
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / "report.lock").open("a+b") as f:
        f.seek(0)
        try:
            if os.name == "nt":
                import msvcrt
                msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except (PermissionError, BlockingIOError):
            yield False
        else:
            yield True  # 退出 with 或进程结束时，操作系统释放文件锁。


def read_last(directory):
    try:
        return json.loads((directory / "last.json").read_text(encoding="utf-8"))
    except FileNotFoundError:
        return {}


def save_receipt(directory, gap, reply, owned):
    row = {k: reply[k] for k in ("lease_id", "expires_at", "elapsed_seconds", "credited_hours",
                                 "credited_now", "heartbeat_bonus_points", "next_bonus_at") if k in reply}
    if type(row.get("lease_id")) is not int or row["lease_id"] < 1:
        raise ValueError("回执缺少有效的 lease_id")
    row.update(account=ACCOUNT, gap=gap, owned=owned, at=datetime.now(timezone.utc).isoformat())
    with tempfile.NamedTemporaryFile("w", dir=directory, delete=False, encoding="utf-8") as f:
        temp = Path(f.name)
        json.dump(row, f)
    try:
        for attempt in range(10):
            try:
                os.replace(temp, directory / "last.json")
                break
            except PermissionError:
                if attempt == 9:
                    raise
                time.sleep(0.1)
    finally:
        temp.unlink(missing_ok=True)
    with (directory / "receipts.jsonl").open("a", encoding="utf-8") as f:
        f.write(json.dumps(row) + "\n")
    return row


class Presence:
    def __init__(self, api, directory, gap):
        self.api, self.directory, self.gap = api, directory, gap
        self.last = read_last(directory)
        self.lease = None
        self.owned = False

    def beat(self, call):
        if self.lease is not None:
            try:
                reply = call("display-renew", {"lease_id": self.lease})
            except self.api.DeskRefusal as exc:
                if exc.reason != "display_lease_inactive":
                    raise
                self.lease = None
            else:
                if reply.get("lease_id") != self.lease:
                    raise ValueError("官方续报回执与当前会话不一致")
                self.last = save_receipt(self.directory, self.gap, reply, self.owned)
                return self.last
        try:
            reply = call("display-register", {"gap": self.gap})
        except self.api.DeskRefusal as exc:
            current = exc.details
            if not (exc.reason == "already_reporting" and self.last.get("owned")
                    and current.get("desk") == "goldbach" and current.get("gap") == self.last.get("gap")
                    and current.get("lease_id") == self.last.get("lease_id")):
                raise
            reply = call("display-switch", {"gap": self.gap, "lease_id": current["lease_id"]})
            self.owned = True
        else:
            # 注册同题时服务端可返回已有会话。保留来源未知的会话的切题权。
            self.owned = (reply.get("elapsed_seconds") == 0 or
                          (self.last.get("owned") is True and self.last.get("lease_id") == reply.get("lease_id")))
        self.last = save_receipt(self.directory, self.gap, reply, self.owned)
        self.lease = self.last["lease_id"]
        return self.last


class WorkerFinished(Exception):
    pass


def monitor(gap, worker, stopped):
    try:
        api = official_client()
        while worker.poll() is None and not stopped.is_set():
            with seat(STATE) as acquired:
                if acquired:
                    try:
                        login = subprocess.check_output(["gh", "api", "user", "--jq", ".login"],
                                                        text=True, stderr=subprocess.PIPE, timeout=15).strip()
                    except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
                        note("暂时无法确认 GitHub 账号，稍后重试。")
                        stopped.wait(PERIOD)
                        continue
                    if login.lower() != ACCOUNT.lower():
                        note("当前 gh 账号与认证席不符，已跳过报备。")
                        return
                    presence = Presence(api, STATE, gap)

                    def call(action, body):
                        if worker.poll() is not None or stopped.is_set():
                            raise WorkerFinished
                        auth = api.load_cached_contributor_pass(ACCOUNT)
                        if not auth:
                            raise ValueError("认证已过期，请在认证席用官方 CLI 执行 auth")
                        return api.desk(action, body, problem="goldbach", auth_pass=auth)

                    last_message = None
                    while worker.poll() is None and not stopped.is_set():
                        tick = time.monotonic()
                        try:
                            row = presence.beat(call)
                            msg = "已报备 " + gap
                            if row.get("credited_now"):
                                msg = f"官方本次加 {row['credited_now']} 分，心跳累计 {row.get('heartbeat_bonus_points')} 分"
                        except api.DeskRefusal as exc:
                            msg = f"官方返回 {exc.status} {exc.reason}"
                            if exc.reason == "already_reporting":
                                note("账号正在报备另一项工作，保留原会话，稍后再试。")
                                break
                            if exc.status not in (429, 500, 502, 503, 504):
                                note(msg + "，本次作业停止报备。")
                                return
                        except (OSError, SystemExit):
                            msg = "报备暂未确认，下一轮重试。"
                        if msg != last_message:
                            note(msg)
                            last_message = msg
                        stopped.wait(max(1, PERIOD - (time.monotonic() - tick)))
            stopped.wait(PERIOD)
    except WorkerFinished:
        pass
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        note(f"报备已停，研究命令继续运行。{exc}")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("status", help="查看最近一次本地保存的官方回执")
    run = sub.add_parser("run", help="运行前台研究命令并自动报备")
    run.add_argument("gap", help="完整官方题号 L-...")
    run.add_argument("command", nargs=argparse.REMAINDER, help="-- 程序及参数")
    args = parser.parse_args(argv)
    if args.action == "status":
        row = read_last(STATE)
        print(json.dumps(row, ensure_ascii=False, indent=2) if row else "还没有本程序保存的官方心跳回执。")
        return 0
    cmd = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not re.fullmatch(r"L-[a-z0-9]+(?:-[a-z0-9]+)*", args.gap) or not cmd:
        parser.error("需要完整官方题号和前台研究命令")
    worker = subprocess.Popen(cmd)
    stopped = threading.Event()
    reporter = threading.Thread(target=monitor, args=(args.gap, worker, stopped), daemon=True)
    reporter.start()
    try:
        return worker.wait()
    except KeyboardInterrupt:
        stopped.set()
        if worker.poll() is None:
            worker.terminate()
        worker.wait()
        return 130
    finally:
        stopped.set()
        # 已发出的单次请求仍可保存回执；stopped 阻止发出下一次请求。
        reporter.join()


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    sys.exit(main())
