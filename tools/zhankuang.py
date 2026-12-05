"""战况板：读官方公开接口，把「分数」和「在攻题现在还能不能交」打成几行字。

交响诗篇每隔几分钟跑一次这个脚本，输出显示在群顶，并带进每位成员的提示词。只读公开接口，不登录、不领题、不提交。

在攻的题写在 goldbach-work/watch.txt，一行一道：
    题号  [parent=父题号]  [备注]
例如：
    L-goldbach-cut-0cc34b4b99e2d649989426ee  parent=L-goldbach-cut-38f34598d950b939207a8b78  六幂 mod16=6 那一半
可在同一行加 receipt=项目内相对路径，指向本人原 checkout 的官方 status --json 状态文件。
如该文件停在送审阶段，战况板按运行号定点查询公开裁决。也可用 status --wait --json 的终态更新原文件。
公共题结题或本人证明/反驳获验后，原登记自动转为历史注释。失败、关领和未知状态保留跟踪。

用法：python tools/zhankuang.py
"""
import json
import os
import re
import stat
import sys
import tempfile
import time
import urllib.parse
import urllib.request
from contextlib import contextmanager
from http.client import HTTPException
from pathlib import Path

HANDLE = "lucifer-st"
BASE = "https://www.goldbach.tech/api"
ROOT = Path(__file__).resolve().parent.parent
WATCH = ROOT / "goldbach-work" / "watch.txt"
LIMITS = "核验资源按当次队列核对：https://www.goldbach.tech/join-zh.txt"
ARCHIVED = "# 已归档 "
ORIGINAL = " ｜登记原文："


def get(path, **params):
    url = BASE + path + ("?" + urllib.parse.urlencode(params) if params else "")
    request = urllib.request.Request(url, headers={"User-Agent": "zhankuang/1"})
    with urllib.request.urlopen(request, timeout=12) as response:
        return json.loads(response.read().decode("utf-8"))


def score_line():
    offset = 0
    for _ in range(8):
        page = get("/rankings", mode="all_time", offset=offset, limit=50)
        items = page.get("items") or []
        for index, row in enumerate(items):
            if str(row.get("handle", "")).lower() == HANDLE:
                return "总榜 %s：%s 分，第 %d 名（通过 %s，拆题 %s）" % (
                    row["handle"], row.get("points"), offset + index + 1, row.get("accepted", 0), row.get("cuts", 0))
        if not page.get("has_more") or not items:
            break
        offset += len(items)
    return "总榜：没找到 %s" % HANDLE


def short(task_id):
    return task_id.replace("L-goldbach-cut-", "")[:8] if task_id.startswith("L-goldbach-cut-") else task_id.replace("L-goldbach-", "")[:28]


def terminal(task):
    if (task.get("refutation") or {}).get("status") == "verified":
        return "公共题已有核验通过的反驳"
    if task.get("proved") is True:
        return "公共题已证"
    if task.get("resolved") is True:
        return "公共题已结题"
    return ""


def state(task):
    """返回公共题的资格与在领/待审数，个人结果仅由本人的回执提供。"""
    final = terminal(task)
    if final:
        return final, ""
    if task.get("claims_closed") is True:
        return "当前关领，保留跟踪", "原因 %s" % (task.get("claims_closed_reason") or task.get("cut_reason") or "未说明")
    if task.get("refutation"):
        return "反驳处理中，保留跟踪", ""
    if any(task.get(key) is not False for key in ("proved", "resolved", "claims_closed")):
        return "公共状态不完整，保留跟踪", ""
    claims, pending = task.get("active_claims"), task.get("pending_verifications")
    detail = "%s 人在领，%s 份待审" % ("?" if claims is None else claims, "?" if pending is None else pending)
    if type(pending) is not int or type(claims) is not int:
        return "领审人数不完整，保留跟踪", detail
    if pending:
        return "开放，但已有人交了在审，风险高", detail
    if claims:
        return "开放，有人在领", detail
    return "开放，没人在领", detail


def parent_risk(parent):
    if terminal(parent):
        return "父题已结题，以本题资格为准"
    if parent.get("pending_verifications"):
        return "父题有 %s 份在审，过了这道就关，风险高" % parent["pending_verifications"]
    if parent.get("active_claims"):
        return "父题有 %s 人在领，要抢时间" % parent["active_claims"]
    if parent.get("claims_closed"):
        return "父题入口已关"
    if parent.get("active_claims") == 0 and parent.get("pending_verifications") == 0:
        return "父题没人在领"
    return "父题状态不完整"


def read_task(task_id):
    task = get("/task", lemma=task_id)
    if not isinstance(task, dict) or task.get("id") != task_id:
        raise ValueError("官方题号未匹配")
    return task


def published_result(receipt, latest):
    private_run = receipt.get("run_id")
    head = receipt.get("submission_id") or receipt.get("head_sha")
    run = private_run if private_run is not None else latest.get("run_id")
    if type(run) is not int or run <= 0:
        return None
    if private_run is None and not re.fullmatch("[a-f0-9]{40}", str(head)):
        return None
    cursor = {"before": f"{run + 1}-1", "view": "summary"}
    page = get("/records", **cursor)
    records = [row for row in page["results"] if row.get("run_id") == run]
    # 同一 run 可能复核多次，服务端按 attempt 降序。私人回执指定了 attempt 时只认那次。
    attempt = receipt.get("run_attempt")
    if attempt is not None:
        records = [row for row in records if row.get("run_attempt") == attempt]
    if not records:
        return None
    row = records[0]
    if (row.get("lemma_id") != receipt["gap"] or row.get("kind") != receipt["kind"]
            or row.get("verdict") not in ("ACCEPTED", "REJECTED")
            or type(row.get("run_attempt")) is not int or row["run_attempt"] < 1
            or (head is not None and row.get("head_sha") != head)
            or (row.get("handle") and str(row["handle"]).lower() != HANDLE)):
        return None
    return row, BASE + "/records?" + urllib.parse.urlencode(cursor)


def own_receipt(task_id, filename, latest):
    if not filename:
        return "", "", ""
    try:
        path = (ROOT / filename).resolve()
        path.relative_to(ROOT)
        receipt = json.loads(path.read_bytes())
        receipt = receipt.get("official_status", receipt)
        if receipt.get("gap") != task_id or str(receipt.get("handle", "")).lower() != HANDLE:
            return "所引回执与本题或账号不符", "unknown", ""
        kind, status = receipt.get("kind"), receipt.get("state")
        if kind not in ("prove", "refute", "cut", "reduce") or status not in (
                "working", "submitted", "checking", "kernel_verified", "rejected", "accepted", "error", "released", "expired"):
            return "所引回执字段未知", "unknown", ""
        run = receipt.get("run_id")
        summary = f"本人回执 {kind} {status}" + (f"，run {run}" if type(run) is int else "")
        confirmed = status == "accepted" and receipt.get("verdict") == "ACCEPTED" and type(run) is int
        if confirmed and kind in ("prove", "refute"):
            return summary, "solved", filename
        if status in ("submitted", "checking", "kernel_verified") or (status == "accepted" and not confirmed):
            try:
                match = published_result(receipt, latest)
            except (OSError, HTTPException, ValueError, TypeError, KeyError, AttributeError):
                match = None
            if match:
                record, source = match
                verdict = record["verdict"]
                summary = f"本人 {kind} {verdict}，run {record['run_id']} 第 {record['run_attempt']} 次"
                return summary, "solved" if verdict == "ACCEPTED" and kind in ("prove", "refute") else "", source
        if status in ("working", "submitted", "checking", "kernel_verified") or (status == "accepted" and not confirmed):
            return summary, "pending", filename
        return summary, "", filename
    except (OSError, ValueError, TypeError, AttributeError):
        return "本人回执未读到", "unknown", ""


@contextmanager
def watch_lock(path):
    # 两次轮询可同时读网络。只串行化短暂的归档更新。
    with path.with_name(path.name + ".lock").open("a+b") as lock:
        lock.seek(0)
        if os.name == "nt":
            import msvcrt
            msvcrt.locking(lock.fileno(), msvcrt.LK_LOCK, 1)
        else:
            import fcntl
            fcntl.flock(lock, fcntl.LOCK_EX)
        yield  # 文件关闭后由系统解锁


def archive_rows(path, changes):
    if not changes:
        return
    with watch_lock(path):
        original = path.read_bytes()
        content = original.decode("utf-8")
        bom = "\ufeff" if content.startswith("\ufeff") else ""
        rows = content.removeprefix(bom).splitlines(keepends=True)
        for index, row in enumerate(rows):
            reason = changes.get(row.rstrip("\r\n"))
            if reason:
                rows[index] = ARCHIVED + reason + ORIGINAL + row
        updated = (bom + "".join(rows)).encode("utf-8")
        if updated == original:
            return
        temp_path = None
        try:
            with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as output:
                temp_path = Path(output.name)
                output.write(updated)
            temp_path.chmod(stat.S_IMODE(path.stat().st_mode))
            # 手工编辑不经过本脚本锁。临时文件生成期间若有变动，留给下轮合并。
            if path.read_bytes() != original:
                raise RuntimeError("登记有并发修改，本轮保留原文件")
            os.replace(temp_path, path)
        finally:
            if temp_path is not None:
                temp_path.unlink(missing_ok=True)


def main():
    lines = []
    try:
        lines.append(score_line())
    except Exception as error:  # 网络问题不该让整块战况没了
        lines.append("总榜：没读到（%s）" % type(error).__name__)
    watched = []
    history = []
    if WATCH.is_file():
        for raw in WATCH.read_text(encoding="utf-8-sig").splitlines():
            if raw.startswith(ARCHIVED):
                history.append(raw[len(ARCHIVED):].split(ORIGINAL, 1)[0])
            parts = raw.split()
            if not parts or parts[0].startswith("#"):
                continue
            parent = next((p.split("=", 1)[1] for p in parts[1:] if p.startswith("parent=")), None)
            receipt = next((p.split("=", 1)[1] for p in parts[1:] if p.startswith("receipt=")), None)
            note = " ".join(p for p in parts[1:] if not p.startswith(("parent=", "receipt=")))
            watched.append((raw, parts[0], parent, receipt, note))
    if not watched:
        lines.append("在攻：没有登记。开始研究一道题时，把题号和父题写进 goldbach-work/watch.txt。")
    changes = {}
    for raw, task_id, parent_id, receipt, note in watched[:8]:
        public_final = ""
        latest = {}
        try:
            task = read_task(task_id)
            public_final = terminal(task)
            latest = task.get("latest") or {}
            verdict, detail = state(task)
            points = task.get("points")
            bounty = f"（{points} 分）" if points is not None else ""
            text = f"{short(task_id)}{bounty}：{verdict}"
            if detail:
                text += "；" + detail
        except Exception as error:
            text = "%s：公共题没读到（%s）" % (short(task_id), type(error).__name__)
        account, receipt_status, source = own_receipt(task_id, receipt, latest)
        own_final = receipt_status == "solved"
        if not (public_final or own_final):
            if parent_id:
                try:
                    text += "；" + parent_risk(read_task(parent_id))
                except Exception:
                    text += "；父题没读到"
            else:
                text += "；没登记父题"
        if account:
            text += "；" + account
        if public_final and receipt_status in ("pending", "unknown"):
            lines.append("待核本人回执 " + text + "（请用官方 status 的最终结果更新所引回执）")
        elif public_final or own_final:
            evidence = BASE + "/task?" + urllib.parse.urlencode({"lemma": task_id}) if public_final else ""
            evidence = "、".join(filter(None, (evidence, source)))
            changes[raw] = f"{time.strftime('%Y-%m-%d')} {text} ｜依据 {evidence}"
            lines.append(("公共题结题 " if public_final else "本人结项 ") + text)
        else:
            if note and not receipt:
                text += "（登记时备注：%s）" % note[:30]
            lines.append("跟踪 " + text)
    try:
        archive_rows(WATCH, changes)
    except (OSError, RuntimeError, UnicodeError) as error:
        lines.append("归档未写入（%s）" % error)
    for archived in history[-3:]:
        lines.append("已归档 " + archived.split(" ｜依据 ", 1)[0])
    if len(watched) > 8:
        lines.append("还有 %d 道没显示，watch.txt 里最多放 8 道。" % (len(watched) - 8))
    lines.append(LIMITS)
    lines.append("读取时间 %s（本机时间）" % time.strftime("%H:%M"))
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
