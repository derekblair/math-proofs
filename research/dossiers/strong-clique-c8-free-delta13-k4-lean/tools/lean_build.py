#!/usr/bin/env python3
"""Sequential Lean 4.33.1 module compiler wrapper obeying BRIEF_K4D13BUILD.md & ERRATA E9."""

import json
import os
import resource
import subprocess
import tempfile
import time
from typing import Dict, List, Optional

RUNNER = "/workspace/research/STRC6/run_low_lean_candidate_v3.sh"
LEAN_BIN = "/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
MLP_TXT = "/tmp/mlp.txt"
DEFAULT_PROGRESS_MD = "/workspace/research/STRC6/k4d13/BUILD_PROGRESS.md"


def build_lean_env(
    extra_olean_dirs: Optional[List[str]] = None,
    extra_env: Optional[Dict[str, str]] = None,
) -> Dict[str, str]:
    with open(MLP_TXT, "r", encoding="utf-8") as f:
        mlp = f.read().strip()
    parts = [p for p in (extra_olean_dirs or []) if p] + [
        p for p in mlp.split(":") if p
    ]
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(parts)
    if extra_env:
        env.update(extra_env)
    return env


def ensure_progress_header(progress_md: str) -> None:
    if not os.path.exists(progress_md) or os.path.getsize(progress_md) == 0:
        os.makedirs(os.path.dirname(os.path.abspath(progress_md)), exist_ok=True)
        with open(progress_md, "w", encoding="utf-8") as f:
            f.write("# K4D13 Lean Build Progress\n\n")
            f.write(
                "| Timestamp | Phase | Module | rc | Wall | VmHWM (MiB) | ru_maxrss (MiB) | PassMax (MiB) | Notes |\n"
            )
            f.write("|---|---|---|---:|---:|---:|---:|---:|---|\n")


def append_progress(
    progress_md: str,
    phase: str,
    job: str,
    rc: int,
    wall_s: float,
    vmhwm_str: str,
    rumax_str: str,
    pass_str: str,
    notes: str,
) -> None:
    ensure_progress_header(progress_md)
    ts = time.strftime("%F %T %Z")
    line = (
        f"| {ts} | {phase} | `{job}` | {rc} | {wall_s:.2f}s | "
        f"{vmhwm_str} | {rumax_str} | {pass_str} | {notes} |\n"
    )
    with open(progress_md, "a", encoding="utf-8") as f:
        f.write(line)


def _find_lean_descendant(root_pid: int, target_lean: str) -> Optional[int]:
    """Find descendant PID whose comm is 'lean' and cmdline contains target_lean."""
    ppid_map: Dict[int, int] = {}
    comms: Dict[int, str] = {}
    for d in os.listdir("/proc"):
        if not d.isdigit():
            continue
        pid = int(d)
        try:
            with open(f"/proc/{d}/stat", "r", encoding="utf-8", errors="replace") as f:
                st = f.read()
            rp = st.rindex(")")
            fields = st[rp + 2 :].split()
            ppid_map[pid] = int(fields[1])
            with open(f"/proc/{d}/comm", "r", encoding="utf-8", errors="replace") as f:
                comms[pid] = f.read().strip()
        except (OSError, ValueError):
            pass

    target_base = os.path.basename(target_lean)
    for pid, comm in comms.items():
        if comm != "lean":
            continue
        cur = pid
        is_desc = False
        seen = 0
        while cur > 1 and seen < 64:
            if cur == root_pid:
                is_desc = True
                break
            cur = ppid_map.get(cur, 0)
            seen += 1
        if not is_desc:
            continue
        try:
            with open(f"/proc/{pid}/cmdline", "rb") as f:
                cl = f.read().decode("utf-8", errors="replace")
            if target_lean in cl or target_base in cl:
                return pid
        except OSError:
            pass
    return None


def _read_proc_mem(lean_pid: int) -> Dict[str, int]:
    """Read VmHWM from /proc/<pid>/status and Rss/Anonymous/File from smaps_rollup (KiB)."""
    res: Dict[str, int] = {}
    try:
        with open(f"/proc/{lean_pid}/status", "r", encoding="utf-8", errors="replace") as f:
            for ln in f:
                if ln.startswith("VmHWM:"):
                    parts = ln.split(":", 1)[1].strip().split()
                    if parts and parts[0].isdigit():
                        res["vmhwm_kb"] = int(parts[0])
                    break
    except OSError:
        pass
    try:
        with open(
            f"/proc/{lean_pid}/smaps_rollup", "r", encoding="utf-8", errors="replace"
        ) as f:
            vals: Dict[str, int] = {}
            for ln in f:
                if ":" in ln:
                    k, v = ln.split(":", 1)
                    parts = v.strip().split()
                    if parts and parts[0].isdigit():
                        vals[k.strip()] = int(parts[0])
            if "Rss" in vals:
                res["smaps_rss_kb"] = vals["Rss"]
            if "Anonymous" in vals:
                res["smaps_anon_kb"] = vals["Anonymous"]
            if "Private_Clean" in vals or "Shared_Clean" in vals:
                res["smaps_file_kb"] = vals.get("Private_Clean", 0) + vals.get(
                    "Shared_Clean", 0
                )
    except OSError:
        pass
    return res


def _run_single_attempt(
    cmd: List[str],
    target_lean: str,
    env: Dict[str, str],
) -> Dict[str, object]:
    """Execute one runner invocation in an isolated fork so RUSAGE_CHILDREN is per-compile."""
    r_fd, w_fd = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(r_fd)
        try:
            with (
                tempfile.TemporaryFile(mode="w+b") as out_f,
                tempfile.TemporaryFile(mode="w+b") as err_f,
            ):
                t0 = time.monotonic()
                proc = subprocess.Popen(
                    cmd, stdout=out_f, stderr=err_f, env=env
                )
                lean_pid: Optional[int] = None
                max_vmhwm_kb = 0
                max_smaps_rss_kb = 0
                max_smaps_anon_kb = 0
                max_smaps_file_kb = 0

                while True:
                    if lean_pid is None or not os.path.exists(f"/proc/{lean_pid}/status"):
                        lean_pid = _find_lean_descendant(proc.pid, target_lean)
                    if lean_pid is not None:
                        mem = _read_proc_mem(lean_pid)
                        max_vmhwm_kb = max(max_vmhwm_kb, mem.get("vmhwm_kb", 0))
                        max_smaps_rss_kb = max(
                            max_smaps_rss_kb, mem.get("smaps_rss_kb", 0)
                        )
                        max_smaps_anon_kb = max(
                            max_smaps_anon_kb, mem.get("smaps_anon_kb", 0)
                        )
                        max_smaps_file_kb = max(
                            max_smaps_file_kb, mem.get("smaps_file_kb", 0)
                        )
                    ret = proc.poll()
                    if ret is not None:
                        break
                    time.sleep(0.05)

                rc = proc.wait()
                wall_s = time.monotonic() - t0
                ru_maxrss_kb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
                out_f.seek(0)
                err_f.seek(0)
                stdout = out_f.read().decode("utf-8", errors="replace")
                stderr = err_f.read().decode("utf-8", errors="replace")

                payload = {
                    "rc": rc,
                    "wall_s": round(wall_s, 3),
                    "vmhwm_kb": max_vmhwm_kb,
                    "ru_maxrss_kb": ru_maxrss_kb,
                    "smaps_rss_kb": max_smaps_rss_kb,
                    "smaps_anon_kb": max_smaps_anon_kb,
                    "smaps_file_kb": max_smaps_file_kb,
                    "stdout": stdout,
                    "stderr": stderr,
                }
        except Exception as exc:
            payload = {
                "rc": 70,
                "wall_s": 0.0,
                "vmhwm_kb": 0,
                "ru_maxrss_kb": 0,
                "smaps_rss_kb": 0,
                "smaps_anon_kb": 0,
                "smaps_file_kb": 0,
                "stdout": "",
                "stderr": f"lean_build internal error: {exc!r}",
            }
        data = json.dumps(payload).encode("utf-8")
        with os.fdopen(w_fd, "wb") as wf:
            wf.write(data)
        os._exit(0)

    os.close(w_fd)
    chunks: List[bytes] = []
    with os.fdopen(r_fd, "rb") as rf:
        while True:
            b = rf.read(65536)
            if not b:
                break
            chunks.append(b)
    os.waitpid(pid, 0)
    return json.loads(b"".join(chunks).decode("utf-8"))


def run_lean_once(
    need_anon: int,
    lean_args: List[str],
    target_lean: str,
    env: Dict[str, str],
    phase: str,
    job_label: str,
    progress_md: str = DEFAULT_PROGRESS_MD,
    allow_rc75_retry: bool = True,
    max_vmhwm_mib: float = 1000.0,
    require_measured: bool = True,
) -> Dict[str, object]:
    """Run one Lean invocation via run_low_lean_candidate_v3.sh, retrying rc=75 up to 30 min."""
    cmd = [RUNNER, str(need_anon), LEAN_BIN, *lean_args]
    t_wait_start: Optional[float] = None
    unmeasured_retries = 0

    while True:
        res = _run_single_attempt(cmd, target_lean, env)
        rc = int(res["rc"])
        wall_s = float(res["wall_s"])
        vmhwm_kb = int(res["vmhwm_kb"])
        ru_kb = int(res["ru_maxrss_kb"])
        smaps_rss_kb = int(res["smaps_rss_kb"])
        smaps_anon_kb = int(res["smaps_anon_kb"])
        smaps_file_kb = int(res["smaps_file_kb"])

        vmhwm_mib = round(vmhwm_kb / 1024.0, 1) if vmhwm_kb > 0 else 0.0
        ru_mib = round(ru_kb / 1024.0, 1) if ru_kb > 0 else 0.0
        pass_kb = max(vmhwm_kb, ru_kb)
        pass_mib = round(pass_kb / 1024.0, 1) if pass_kb > 0 else 0.0
        over = pass_kb > int(max_vmhwm_mib * 1024)

        vmhwm_str = f"{vmhwm_mib:.1f}" if vmhwm_kb > 0 else "0"
        ru_str = f"{ru_mib:.1f}" if ru_kb > 0 else "0"
        pass_str = f"{pass_mib:.1f}" if pass_kb > 0 else "0"

        notes = f"need={need_anon}"
        if smaps_rss_kb > 0 or smaps_anon_kb > 0 or smaps_file_kb > 0:
            notes += (
                f" smaps(Rss={smaps_rss_kb/1024.0:.1f}MiB,"
                f"Anon={smaps_anon_kb/1024.0:.1f}MiB,"
                f"File={smaps_file_kb/1024.0:.1f}MiB)"
            )
        if over:
            notes += " OVER_1000MIB"
        append_progress(
            progress_md, phase, job_label, rc, wall_s, vmhwm_str, ru_str, pass_str, notes
        )

        if rc == 75 and allow_rc75_retry:
            if t_wait_start is None:
                t_wait_start = time.monotonic()
            if time.monotonic() - t_wait_start >= 1800.0:
                raise RuntimeError(
                    f"BLOCKED: Lean runner returned rc=75 for 30+ min continuously on {job_label}"
                )
            time.sleep(20)
            continue

        if rc == 0 and require_measured and (vmhwm_kb == 0 or ru_kb == 0):
            unmeasured_retries += 1
            if unmeasured_retries <= 2:
                continue
            if ru_kb == 0:
                raise RuntimeError(
                    f"Unmeasured memory (ru_maxrss=0) after retries on {job_label}"
                )

        return {
            "rc": rc,
            "wall_s": wall_s,
            "vmhwm_kb": vmhwm_kb,
            "vmhwm_mib": vmhwm_mib,
            "ru_maxrss_kb": ru_kb,
            "ru_maxrss_mib": ru_mib,
            "pass_mib": pass_mib,
            "over_1000_mib": over,
            "smaps": {
                "rss_mib": round(smaps_rss_kb / 1024.0, 1),
                "anon_mib": round(smaps_anon_kb / 1024.0, 1),
                "file_mib": round(smaps_file_kb / 1024.0, 1),
            },
            "stdout": res["stdout"],
            "stderr": res["stderr"],
        }
