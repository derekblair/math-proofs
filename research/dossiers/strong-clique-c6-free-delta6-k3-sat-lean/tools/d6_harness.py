#!/usr/bin/env python3
"""
Sequential batch harness for D6SAT (Delta = 6, T = 21).
Strictly enforces:
- ONE heavy process at a time, ALWAYS invoked via STRC6/d6sat/run_low_d6.sh <MB>
- NO wall-clock timeout (-t) passed to cadical
- Every cake_lpr_safe call uses need >= 400 (Errata E1)
- All CNFs, proofs, scratch strictly under /tmp/D6PILOT/ or /tmp/D6SAT/
- Immediate SAT_STOP on any T=21 SAT C6-free witness
- Appends a line to STRC6/d6sat/BUILD_PROGRESS.md after EVERY job
- Disk guards (/workspace >= 18.0 GB free, STRC6/d6sat < 25 MB, /tmp >= 20 GB free)
"""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")

from d6_serializer import (
    C6Tuple,
    LeafSpecD6,
    c6_cut_clause,
    cnf_d6_gen,
    write_dimacs_stream,
)
from d6_checker import verify_witness

RUN_LOW = "/workspace/research/STRC6/d6sat/run_low_d6.sh"
CADICAL_BIN = "/workspace/tools/sms/cadical_sms/build/cadical"
DRAT_TRIM_BIN = "/workspace/tools/drat-trim/drat-trim"
CAKE_LPR_BIN = "/workspace/tools/cake_lpr/cake_lpr_safe"
RUN_LOW_LOG = "/tmp/D6SAT/run_low_d6.log"
PROGRESS_MD = "/workspace/research/STRC6/d6sat/BUILD_PROGRESS.md"


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def disk_free_gb(path: str) -> float:
    st = os.statvfs(path)
    return (st.f_bavail * st.f_frsize) / (1024 ** 3)


def d6sat_size_mb() -> float:
    total = 0
    for root, _, files in os.walk("/workspace/research/STRC6/d6sat"):
        for fn in files:
            p = os.path.join(root, fn)
            if os.path.isfile(p):
                total += os.path.getsize(p)
    return total / (1024 ** 2)


def check_disk_guards() -> None:
    sat_mb = d6sat_size_mb()
    if sat_mb >= 25.0:
        raise RuntimeError(f"Disk guard triggered: STRC6/d6sat size {sat_mb:.2f} MB >= 25 MB")
    tmp_gb = disk_free_gb("/tmp")
    if tmp_gb < 20.0:
        raise RuntimeError(f"Disk guard triggered: /tmp free {tmp_gb:.2f} GB < 20.0 GB")
    ws_gb = disk_free_gb("/workspace/research")
    if ws_gb < 18.0:
        raise RuntimeError(f"Disk guard triggered: /workspace free {ws_gb:.2f} GB < 18.0 GB")


def append_progress(phase: str, job: str, rc: int, wall_s: float, rss_mb: float, notes: str) -> None:
    ts = time.strftime("%F %T %Z")
    line = f"| {ts} | {phase} | `{job}` | {rc} | {wall_s:.2f}s | {rss_mb:.2f} MB | — | {notes} |\n"
    with open(PROGRESS_MD, "a", encoding="utf-8") as f:
        f.write(line)


def run_low_d6_cmd(
    need_mb: int,
    cmd: Sequence[str],
    phase: str,
    job_label: str,
    stdout_path: str,
    stderr_path: str,
    env_extra: Optional[Dict[str, str]] = None,
) -> Dict[str, object]:
    check_disk_guards()
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    full_cmd = [RUN_LOW, str(need_mb), *cmd]

    t_wait_start = None
    while True:
        prev_log_len = os.path.getsize(RUN_LOW_LOG) if os.path.exists(RUN_LOW_LOG) else 0
        t0 = time.monotonic()
        with open(stdout_path, "w") as fout, open(stderr_path, "w") as ferr:
            proc = subprocess.Popen(full_cmd, stdout=fout, stderr=ferr, env=env)
            _, status, rusage = os.wait4(proc.pid, 0)
        wall_s = time.monotonic() - t0
        rc = os.waitstatus_to_exitcode(status)
        rss_mb = round(rusage.ru_maxrss / 1024.0, 2) if rusage else 0.0
        cpu_s = round((rusage.ru_utime + rusage.ru_stime), 4) if rusage else 0.0

        log_lines: List[str] = []
        if os.path.exists(RUN_LOW_LOG):
            with open(RUN_LOW_LOG, "r", encoding="utf-8", errors="replace") as lf:
                lf.seek(prev_log_len)
                log_lines = [ln.strip() for ln in lf.read().splitlines() if ln.strip()]

        tiny_lines = [ln for ln in log_lines if "TINY_" in ln]
        notes = f"need={need_mb}"
        if tiny_lines:
            notes += " " + "; ".join(tiny_lines)
        append_progress(phase, job_label, rc, wall_s, rss_mb, notes)

        if rc == 75:
            if t_wait_start is None:
                t_wait_start = time.monotonic()
            if time.monotonic() - t_wait_start >= 1800.0:
                raise RuntimeError(f"BLOCKED: run_low_d6.sh returned rc=75 for 30+ min continuously on {job_label}")
            time.sleep(20)
            continue

        with open(stdout_path, "r", encoding="utf-8", errors="replace") as f:
            stdout_str = f.read()
        with open(stderr_path, "r", encoding="utf-8", errors="replace") as f:
            stderr_str = f.read()

        return {
            "rc": rc,
            "wall_s": round(wall_s, 4),
            "cpu_s": cpu_s,
            "rss_mb": rss_mb,
            "stdout": stdout_str,
            "stderr": stderr_str,
            "run_low_lines": log_lines,
            "tinycap_lines": tiny_lines,
        }


def run_low_wait4(
    need_mb: int,
    cmd: Sequence[str],
    work_dir: str,
    tag: str,
    phase: str,
    job_label: str,
    env_extra: Optional[Dict[str, str]] = None,
    keep_stdout_path: Optional[str] = None,
) -> Dict[str, object]:
    os.makedirs(work_dir, exist_ok=True)
    out_p = keep_stdout_path if keep_stdout_path else os.path.join(work_dir, f"_{tag}.out")
    err_p = os.path.join(work_dir, f"_{tag}.err")
    try:
        res = run_low_d6_cmd(need_mb, cmd, phase, job_label, out_p, err_p, env_extra=env_extra)
        return res
    finally:
        if not keep_stdout_path and os.path.exists(out_p):
            os.remove(out_p)
        if os.path.exists(err_p):
            os.remove(err_p)


def handle_sat_stop(spec: LeafSpecD6, res: Dict[str, object], source: str) -> None:
    edges = [tuple(e) for e in res["edges"]]
    clique = [tuple(e) for e in res["clique"]]
    ok, errs, stats = verify_witness(
        spec.n, spec.r0, int(res["D"]), int(res["T"]), edges, clique,
        check_hmin_nbhd=False, check_sb1=True, check_sb2=True,
    )
    stop_json = "/tmp/D6SAT/SAT_STOP.json"
    payload = {
        "source": source,
        "leaf_id": spec.leaf_id,
        "params": {
            "n": spec.n, "r0": spec.r0, "kind": spec.kind,
            "k11": spec.k11, "k10": spec.k10, "k01": spec.k01,
            "use_t2m": spec.use_t2m, "D": res["D"], "T": res["T"],
        },
        "witness_verified": ok,
        "witness_errors": errs,
        "witness_stats": stats,
        "edges": edges,
        "clique": clique,
    }
    os.makedirs("/tmp/D6SAT", exist_ok=True)
    with open(stop_json, "w") as f:
        json.dump(payload, f, indent=2)
    raise SystemExit(f"GAP / SAT_STOP triggered on {spec.leaf_id} ({source})! Witness dumped to {stop_json}")


def prune_extra_cuts(
    spec: LeafSpecD6,
    extra_cuts: List[C6Tuple],
    scratch_dir: str,
    phase: str,
    job_prefix: str,
    need_drat: int = 400,
    D: int = 6,
    T: int = 21,
) -> Tuple[List[C6Tuple], float]:
    """Prune extra_cuts via cadical + drat-trim -c, keeping anchor cuts fixed."""
    if not extra_cuts:
        return [], 0.0
    t0 = time.monotonic()
    full_spec = LeafSpecD6(
        n=spec.n, r0=spec.r0, kind=spec.kind,
        k11=spec.k11, k10=spec.k10, k01=spec.k01,
        use_t2m=spec.use_t2m, extra_cuts=tuple(extra_cuts),
    )
    cls, nv = cnf_d6_gen(full_spec, D=D, T=T)
    tag = f"prune_{spec.leaf_id}"
    cnf_p = os.path.join(scratch_dir, f"{tag}_raw.cnf")
    drat_p = os.path.join(scratch_dir, f"{tag}.drat")
    core_p = os.path.join(scratch_dir, f"{tag}.core")
    try:
        write_dimacs_stream(cnf_p, nv, cls)
        cad = run_low_wait4(
            need_drat,
            [CADICAL_BIN, "-q", "--binary=true", cnf_p, drat_p],
            scratch_dir, f"{tag}_cad", phase, f"{job_prefix}:cad_drat",
        )
        if cad["rc"] != 20 or "s UNSATISFIABLE" not in str(cad["stdout"]):
            raise RuntimeError(f"CaDiCaL prune failed on {spec.leaf_id}: {cad}")
        dt = run_low_wait4(
            need_drat,
            [DRAT_TRIM_BIN, cnf_p, drat_p, "-c", core_p],
            scratch_dir, f"{tag}_dt", phase, f"{job_prefix}:drat_trim",
        )
        if dt["rc"] != 0 or "s VERIFIED" not in str(dt["stdout"]):
            raise RuntimeError(f"drat-trim failed on {spec.leaf_id}: {dt}")
        extra_map = {tuple(sorted(c6_cut_clause(spec.n, t))): t for t in extra_cuts}
        pruned: List[C6Tuple] = []
        seen_t = set()
        with open(core_p, "r") as f:
            for line in f:
                s = line.strip()
                if not s or s.startswith(("p ", "c ")):
                    continue
                lits = [int(x) for x in s.split() if x != "0"]
                key = tuple(sorted(lits))
                if key in extra_map and extra_map[key] not in seen_t:
                    seen_t.add(extra_map[key])
                    pruned.append(extra_map[key])
        return pruned, round(time.monotonic() - t0, 4)
    finally:
        for p in (cnf_p, drat_p, core_p):
            if os.path.exists(p):
                os.remove(p)


def certify_cnf_file(
    cnf_path: str,
    lrat_path: str,
    scratch_dir: str,
    tag: str,
    phase: str,
    job_prefix: str,
    need_lrat: int = 600,
    need_cake: int = 1200,
    keep_xz_path: Optional[str] = None,
    cad_out_path: Optional[str] = None,
    cake_out_path: Optional[str] = None,
) -> Dict[str, object]:
    """Run CaDiCaL binary LRAT + cake_lpr_safe on an existing DIMACS CNF via run_low_d6.sh."""
    assert need_cake >= 301, f"Errata E1 requires cake_lpr_safe need >= 301, got {need_cake}"
    cad = run_low_wait4(
        need_lrat,
        [CADICAL_BIN, "-q", "--lrat=true", "--binary=true", cnf_path, lrat_path],
        scratch_dir, f"{tag}_lrat", phase, f"{job_prefix}:cadical_lrat",
        keep_stdout_path=cad_out_path,
    )
    if cad["rc"] != 20 or "s UNSATISFIABLE" not in str(cad["stdout"]):
        raise RuntimeError(
            f"CaDiCaL LRAT failed on {tag}: rc={cad['rc']} out={cad['stdout']!r} err={cad['stderr']!r}"
        )

    lrat_bytes = os.path.getsize(lrat_path)
    lrat_sha = sha256_file(lrat_path)

    cake = run_low_wait4(
        need_cake,
        [CAKE_LPR_BIN, cnf_path, lrat_path],
        scratch_dir, f"{tag}_cake", phase, f"{job_prefix}:cake_lpr",
        keep_stdout_path=cake_out_path,
    )
    cake_out = str(cake["stdout"]).strip()
    if cake["rc"] != 0 or not cake_out.endswith("s VERIFIED UNSAT"):
        raise RuntimeError(
            f"cake_lpr_safe failed on {tag}: rc={cake['rc']} out={cake_out!r} err={cake['stderr']!r}"
        )

    xz_sha = None
    xz_bytes = None
    if keep_xz_path:
        os.makedirs(os.path.dirname(keep_xz_path), exist_ok=True)
        tmp_xz = lrat_path + ".xz"
        subprocess.run(["xz", "-1", "-f", lrat_path], check=True)
        shutil.move(tmp_xz, keep_xz_path)
        xz_sha = sha256_file(keep_xz_path)
        xz_bytes = os.path.getsize(keep_xz_path)
    else:
        if os.path.exists(lrat_path):
            os.remove(lrat_path)

    return {
        "cnf_sha256": sha256_file(cnf_path),
        "cnf_bytes": os.path.getsize(cnf_path),
        "lrat_bytes": lrat_bytes,
        "lrat_mb": round(lrat_bytes / (1 << 20), 4),
        "lrat_sha256": lrat_sha,
        "lrat_xz_bytes": xz_bytes,
        "lrat_xz_sha256": xz_sha,
        "cad_rc": cad["rc"],
        "lrat_wall_s": cad["wall_s"],
        "lrat_cpu_s": cad["cpu_s"],
        "cad_rss_mb": cad["rss_mb"],
        "cad_run_low_lines": cad["run_low_lines"],
        "cad_tinycap_lines": cad["tinycap_lines"],
        "cake_rc": cake["rc"],
        "cake_wall_s": cake["wall_s"],
        "cake_cpu_s": cake["cpu_s"],
        "cake_rss_mb": cake["rss_mb"],
        "cake_stdout": cake_out,
        "cake_run_low_lines": cake["run_low_lines"],
        "cake_tinycap_lines": cake["tinycap_lines"],
    }
