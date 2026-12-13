#!/usr/bin/env python3
"""Sequential Lean 4.33.1 module compiler wrapper obeying BRIEF_D6BUILD.md rules."""

import os
import re
import subprocess
import sys
import threading
import time
from typing import Dict, List, Optional, Tuple

RUNNER = "/workspace/research/STRC6/run_low_lean_candidate_v3.sh"
LEAN_BIN = "/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
MLP_TXT = "/tmp/mlp.txt"
VMHWM_LOG = "/tmp/D6SAT/vmhwm.log"
PROGRESS_MD = "/workspace/research/STRC6/d6sat/BUILD_PROGRESS.md"


def build_lean_env(extra_olean_dirs: Optional[List[str]] = None, extra_env: Optional[Dict[str, str]] = None) -> Dict[str, str]:
    with open(MLP_TXT, "r", encoding="utf-8") as f:
        mlp = f.read().strip()
    parts = [p for p in (extra_olean_dirs or []) if p] + [p for p in mlp.split(":") if p]
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(parts)
    if extra_env:
        env.update(extra_env)
    return env


def append_progress(phase: str, job: str, rc: int, wall_s: float, vmhwm_mb: str, anon_mb: str, notes: str) -> None:
    ts = time.strftime("%F %T %Z")
    line = f"| {ts} | {phase} | `{job}` | {rc} | {wall_s:.2f}s | {vmhwm_mb} | {anon_mb} | {notes} |\n"
    with open(PROGRESS_MD, "a", encoding="utf-8") as f:
        f.write(line)


def read_vmhwm_line_after(target_lean: str, prev_len: int) -> Tuple[Optional[int], Optional[int], bool, str]:
    """Wait briefly for vmhwm_watch.py (0.25s period) and read matching entry."""
    for _ in range(16):
        if os.path.exists(VMHWM_LOG):
            with open(VMHWM_LOG, "r", encoding="utf-8", errors="replace") as f:
                data = f.read()
            if len(data) > prev_len:
                new_chunk = data[prev_len:]
                lines = [ln.strip() for ln in new_chunk.splitlines() if ln.strip()]
                matched = None
                for ln in reversed(lines):
                    if target_lean in ln or os.path.basename(target_lean) in ln:
                        matched = ln
                        break
                if matched is None and len(lines) == 1 and lines[0].endswith(" ?"):
                    matched = lines[0]
                if matched is not None:
                    m_hwm = re.search(r"VmHWM=(\d+)MB", matched)
                    m_an = re.search(r"peakAnon\+Shmem=(\d+)MB", matched)
                    hwm = int(m_hwm.group(1)) if m_hwm else None
                    anon = int(m_an.group(1)) if m_an else None
                    over = "OVER_1GB" in matched or (hwm is not None and hwm > 1000)
                    return hwm, anon, over, matched
        time.sleep(0.15)
    return None, None, False, ""


def _sample_lean_smaps(root_pid: int, target_substr: str, stop_ev: threading.Event, stats: Dict[str, int]) -> None:
    """Passively observe /proc/<pid>/smaps_rollup for lean descendant."""
    lean_pid: Optional[int] = None
    while not stop_ev.is_set():
        if lean_pid is None or not os.path.exists(f"/proc/{lean_pid}/smaps_rollup"):
            lean_pid = None
            for d in os.listdir("/proc"):
                if not d.isdigit():
                    continue
                try:
                    comm = open(f"/proc/{d}/comm", "r").read().strip()
                    if comm != "lean":
                        continue
                    cl = open(f"/proc/{d}/cmdline", "rb").read().decode(errors="replace")
                    if target_substr in cl:
                        lean_pid = int(d)
                        break
                except OSError:
                    pass
        if lean_pid is not None:
            try:
                txt = open(f"/proc/{lean_pid}/smaps_rollup", "r").read()
                vals: Dict[str, int] = {}
                for ln in txt.splitlines():
                    if ":" in ln:
                        k, v = ln.split(":", 1)
                        parts = v.strip().split()
                        if parts and parts[0].isdigit():
                            vals[k.strip()] = int(parts[0])
                rss = vals.get("Rss", 0)
                anon = vals.get("Anonymous", 0)
                file_clean = vals.get("Private_Clean", 0) + vals.get("Shared_Clean", 0)
                stats["peak_smaps_rss_kb"] = max(stats.get("peak_smaps_rss_kb", 0), rss)
                stats["peak_smaps_anon_kb"] = max(stats.get("peak_smaps_anon_kb", 0), anon)
                stats["peak_smaps_file_kb"] = max(stats.get("peak_smaps_file_kb", 0), file_clean)
            except OSError:
                pass
        stop_ev.wait(0.1)


def run_lean_once(
    need_anon: int,
    lean_args: List[str],
    target_lean: str,
    env: Dict[str, str],
    phase: str,
    job_label: str,
    observe_smaps: bool = False,
    allow_rc75_retry: bool = True,
) -> Dict[str, object]:
    """Run one Lean invocation via run_low_lean_candidate_v3.sh, retrying rc=75 up to 30 min."""
    cmd = [RUNNER, str(need_anon), LEAN_BIN, *lean_args]
    t_wait_start = None
    while True:
        prev_len = os.path.getsize(VMHWM_LOG) if os.path.exists(VMHWM_LOG) else 0
        stop_ev = threading.Event()
        smaps_stats: Dict[str, int] = {}
        obs_thr = None
        t0 = time.monotonic()
        proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            env=env,
        )
        if observe_smaps:
            obs_thr = threading.Thread(
                target=_sample_lean_smaps,
                args=(proc.pid, os.path.basename(target_lean), stop_ev, smaps_stats),
                daemon=True,
            )
            obs_thr.start()
        out, err = proc.communicate()
        wall_s = time.monotonic() - t0
        if obs_thr is not None:
            stop_ev.set()
            obs_thr.join(timeout=1.0)
        rc = proc.returncode
        hwm, anon, over, vline = read_vmhwm_line_after(target_lean, prev_len)
        hwm_str = f"{hwm} MB" if hwm is not None else "?"
        anon_str = f"{anon} MB" if anon is not None else "?"
        notes = f"need={need_anon}"
        if observe_smaps and smaps_stats:
            notes += (
                f" smaps(Rss={smaps_stats.get('peak_smaps_rss_kb',0)//1024}MB,"
                f"Anon={smaps_stats.get('peak_smaps_anon_kb',0)//1024}MB,"
                f"File={smaps_stats.get('peak_smaps_file_kb',0)//1024}MB)"
            )
        if over:
            notes += " OVER_1GB"
        append_progress(phase, job_label, rc, wall_s, hwm_str, anon_str, notes)

        if rc == 75 and allow_rc75_retry:
            if t_wait_start is None:
                t_wait_start = time.monotonic()
            if time.monotonic() - t_wait_start >= 1800.0:
                raise RuntimeError(f"BLOCKED: Lean runner returned rc=75 for 30+ min continuously on {job_label}")
            time.sleep(20)
            continue

        return {
            "rc": rc,
            "wall_s": round(wall_s, 3),
            "vmhwm_mb": hwm,
            "anon_mb": anon,
            "over_1gb": over,
            "vmhwm_line": vline,
            "smaps": smaps_stats,
            "stdout": out,
            "stderr": err,
        }
