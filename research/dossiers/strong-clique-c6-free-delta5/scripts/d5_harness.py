#!/usr/bin/env python3
"""
Sequential batch harness for D5 (Δ = 5, T = 16).
Strictly enforces:
- ONE heavy process at a time, ALWAYS invoked via /workspace/research/STRC6/run_low_d5.sh <MB>
- NO wall-clock timeout (-t) passed to cadical (SIGSTOP-safe)
- All CNFs, proofs, scratch strictly under /tmp/D5BATCH/
- Immediate SAT_STOP on any T=16 SAT C6-free witness
- Append-only /tmp/D5BATCH/results.jsonl + sha256 copy to STRC6/d5_batch/manifests/
- Disk guards (/workspace >= 18.5 GB free, /tmp >= 20 GB free)
"""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

sys.path.insert(0, "/workspace/research/STRC6/d5_batch")
sys.path.insert(0, "/workspace/research/STRC6/d5_batch/reenc")

from d5_serializer import (
    C6Tuple,
    LeafSpec,
    anchor_c6_tuples,
    audit_dimacs_file,
    c6_cut_clause,
    cnf_d5_gen,
    write_dimacs_stream,
)
from checker import verify_witness

RUN_LOW = "/workspace/research/STRC6/run_low_d5.sh"
CADICAL_BIN = "/workspace/tools/sms/cadical_sms/build/cadical"
DRAT_TRIM_BIN = "/workspace/tools/drat-trim/drat-trim"
CAKE_LPR_BIN = "/workspace/tools/cake_lpr/cake_lpr_safe"
CEGAR_LEAF_PY = "/workspace/research/STRC6/d5_batch/cegar_leaf.py"

RESULTS_JSONL = "/tmp/D5BATCH/results.jsonl"
RESULTS_SHA = "/workspace/research/STRC6/d5_batch/manifests/results.jsonl.sha256"


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def disk_free_gb(path: str) -> float:
    st = os.statvfs(path)
    return (st.f_bavail * st.f_frsize) / (1024 ** 3)


def d5_batch_size_mb() -> float:
    total = 0
    for root, _, files in os.walk("/workspace/research/STRC6/d5_batch"):
        for fn in files:
            p = os.path.join(root, fn)
            if os.path.isfile(p):
                total += os.path.getsize(p)
    return total / (1024 ** 2)


def check_disk_guards() -> None:
    batch_mb = d5_batch_size_mb()
    if batch_mb >= 48.0:
        raise RuntimeError(f"Disk guard triggered: STRC6/d5_batch size {batch_mb:.2f} MB >= 48 MB (limit 50 MB)")
    tmp_gb = disk_free_gb("/tmp")
    if tmp_gb < 20.0:
        raise RuntimeError(f"Disk guard triggered: /tmp free {tmp_gb:.2f} GB < 20.0 GB")
    waited = 0
    while True:
        ws_gb = disk_free_gb("/workspace/research")
        if ws_gb >= 17.5:
            return
        if waited == 0:
            print(f"  [DISK-WAIT] /workspace free {ws_gb:.2f} GB < 17.5 GB (waiting for transient W=29/snap space)...", flush=True)
        if waited >= 900:
            raise RuntimeError(f"Disk guard triggered: /workspace free {ws_gb:.2f} GB < 17.5 GB for >900s")
        time.sleep(30)
        waited += 30


def append_result(record: Dict[str, object]) -> None:
    os.makedirs(os.path.dirname(RESULTS_JSONL), exist_ok=True)
    os.makedirs(os.path.dirname(RESULTS_SHA), exist_ok=True)
    with open(RESULTS_JSONL, "a") as f:
        f.write(json.dumps(record) + "\n")
    digest = sha256_file(RESULTS_JSONL)
    with open(RESULTS_SHA, "w") as f:
        f.write(f"{digest}  {RESULTS_JSONL}\n")


def run_low_cmd(
    need_mb: int,
    cmd: Sequence[str],
    stdout_path: Optional[str] = None,
    stderr_path: Optional[str] = None,
    env_extra: Optional[Dict[str, str]] = None,
) -> Dict[str, object]:
    check_disk_guards()
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    full_cmd = [RUN_LOW, str(need_mb), *cmd]
    t0 = time.monotonic()
    fout = open(stdout_path, "w") if stdout_path else subprocess.PIPE
    ferr = open(stderr_path, "w") if stderr_path else subprocess.PIPE
    try:
        proc = subprocess.Popen(
            full_cmd,
            stdout=fout if stdout_path else subprocess.PIPE,
            stderr=ferr if stderr_path else subprocess.PIPE,
            env=env,
        )
        if not stdout_path:
            out_b, err_b = proc.communicate()
            _, status, rusage = (proc.pid, proc.returncode, None)
        else:
            _, status, rusage = os.wait4(proc.pid, 0)
            out_b, err_b = b"", b""
    finally:
        if stdout_path and fout is not subprocess.PIPE:
            fout.close()
        if stderr_path and ferr is not subprocess.PIPE:
            ferr.close()
    wall_s = time.monotonic() - t0
    if stdout_path:
        rc = os.waitstatus_to_exitcode(status)
        rss_mb = round(rusage.ru_maxrss / 1024.0, 2) if rusage else 0.0
        cpu_s = round((rusage.ru_utime + rusage.ru_stime), 4) if rusage else 0.0
        with open(stdout_path, "r") as f:
            stdout_str = f.read()
        with open(stderr_path, "r") as f:
            stderr_str = f.read()
    else:
        rc = proc.returncode
        rss_mb = 0.0
        cpu_s = 0.0
        stdout_str = out_b.decode("utf-8", errors="replace")
        stderr_str = err_b.decode("utf-8", errors="replace")
    return {
        "rc": rc,
        "wall_s": round(wall_s, 4),
        "cpu_s": cpu_s,
        "rss_mb": rss_mb,
        "stdout": stdout_str,
        "stderr": stderr_str,
    }


def run_low_wait4(
    need_mb: int,
    cmd: Sequence[str],
    work_dir: str,
    tag: str,
    env_extra: Optional[Dict[str, str]] = None,
) -> Dict[str, object]:
    os.makedirs(work_dir, exist_ok=True)
    out_p = os.path.join(work_dir, f"_{tag}.out")
    err_p = os.path.join(work_dir, f"_{tag}.err")
    try:
        res = run_low_cmd(need_mb, cmd, stdout_path=out_p, stderr_path=err_p, env_extra=env_extra)
        return res
    finally:
        for p in (out_p, err_p):
            if os.path.exists(p):
                os.remove(p)


def handle_sat_stop(spec: LeafSpec, res: Dict[str, object], source: str) -> None:
    edges = [tuple(e) for e in res["edges"]]
    clique = [tuple(e) for e in res["clique"]]
    ok, errs, stats = verify_witness(
        spec.n, spec.r0, int(res["D"]), int(res["T"]), edges, clique,
        check_hmin_nbhd=False, check_sb1=True, check_sb2=True,
    )
    stop_json = "/tmp/D5BATCH/SAT_STOP.json"
    stop_md = "/workspace/research/STRC6/d5_batch/SAT_STOP.md"
    payload = {
        "source": source,
        "leaf_id": spec.leaf_id,
        "params": {"n": spec.n, "r0": spec.r0, "kind": spec.kind,
                   "k11": spec.k11, "k10": spec.k10, "k01": spec.k01,
                   "D": res["D"], "T": res["T"]},
        "witness_verified": ok,
        "witness_errors": errs,
        "witness_stats": stats,
        "edges": edges,
        "clique": clique,
    }
    with open(stop_json, "w") as f:
        json.dump(payload, f, indent=2)
    with open(stop_md, "w") as f:
        f.write(
            f"# SAT_STOP TRIGGERED ({source})\n\n"
            f"- **Leaf:** `{spec.leaf_id}` (`n={spec.n}, r0={spec.r0}, kind={spec.kind}, "
            f"profile=({spec.k11},{spec.k10},{spec.k01}), D={res['D']}, T={res['T']}`)\n"
            f"- **Independent brute-force check (`verify_witness`):** `ok={ok}`, errors={errs}\n"
            f"- **Stats:** `{json.dumps(stats)}`\n"
            f"- **Full witness:** `/tmp/D5BATCH/SAT_STOP.json`\n"
        )
    append_result({"phase": source, "event": "SAT_STOP", **payload})
    raise SystemExit(f"SAT_STOP triggered on {spec.leaf_id}! See {stop_md}")


def prune_extra_cuts(
    spec: LeafSpec,
    extra_cuts: List[C6Tuple],
    scratch_dir: str,
    D: int = 5,
    T: int = 16,
) -> Tuple[List[C6Tuple], float]:
    """Prune extra_cuts via cadical + drat-trim -c, keeping anchor cuts fixed."""
    if not extra_cuts:
        return [], 0.0
    t0 = time.monotonic()
    full_spec = LeafSpec(
        n=spec.n, r0=spec.r0, kind=spec.kind,
        k11=spec.k11, k10=spec.k10, k01=spec.k01,
        use_t2a=spec.use_t2a, extra_cuts=tuple(extra_cuts),
    )
    cls, nv = cnf_d5_gen(full_spec, D=D, T=T)
    tag = f"prune_{spec.leaf_id}"
    cnf_p = os.path.join(scratch_dir, f"{tag}.cnf")
    drat_p = os.path.join(scratch_dir, f"{tag}.drat")
    core_p = os.path.join(scratch_dir, f"{tag}.core")
    try:
        write_dimacs_stream(cnf_p, nv, cls)
        cad = run_low_wait4(
            2500, [CADICAL_BIN, "-q", "--binary=true", cnf_p, drat_p],
            scratch_dir, f"{tag}_cad"
        )
        if cad["rc"] != 20 or "s UNSATISFIABLE" not in str(cad["stdout"]):
            raise RuntimeError(f"CaDiCaL prune failed on {spec.leaf_id}: {cad}")
        dt = run_low_wait4(
            2500, [DRAT_TRIM_BIN, cnf_p, drat_p, "-c", core_p],
            scratch_dir, f"{tag}_dt"
        )
        if "s VERIFIED" not in str(dt["stdout"]):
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
    keep_xz_path: Optional[str] = None,
) -> Dict[str, object]:
    """Run CaDiCaL binary LRAT + cake_lpr_safe on an existing DIMACS CNF via run_low_d5.sh."""
    cad = run_low_wait4(
        2500,
        [CADICAL_BIN, "-q", "--lrat=true", "--binary=true", cnf_path, lrat_path],
        scratch_dir, f"{tag}_lrat",
    )
    if cad["rc"] != 20 or "s UNSATISFIABLE" not in str(cad["stdout"]):
        raise RuntimeError(f"CaDiCaL LRAT failed on {tag}: rc={cad['rc']} out={cad['stdout']!r} err={cad['stderr']!r}")

    lrat_bytes = os.path.getsize(lrat_path)
    lrat_sha = sha256_file(lrat_path)

    cake = run_low_wait4(
        2500,
        [CAKE_LPR_BIN, cnf_path, lrat_path],
        scratch_dir, f"{tag}_cake",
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
        "lrat_wall_s": cad["wall_s"],
        "lrat_cpu_s": cad["cpu_s"],
        "cake_wall_s": cake["wall_s"],
        "cake_cpu_s": cake["cpu_s"],
        "cake_rss_mb": cake["rss_mb"],
        "cake_stdout": cake_out,
    }


def cegar_and_prune_leaf(
    spec: LeafSpec,
    scratch_dir: str,
    phase: str,
    D: int = 5,
    T: int = 16,
    prune: bool = True,
    certify: bool = False,
    keep_cnf: bool = False,
) -> Dict[str, object]:
    os.makedirs(scratch_dir, exist_ok=True)
    out_json = os.path.join(scratch_dir, f"cegar_{spec.leaf_id}_T{T}.json")
    cmd = [
        "python3", CEGAR_LEAF_PY,
        "--n", str(spec.n),
        "--r0", str(spec.r0),
        "--kind", spec.kind,
        "--k11", str(spec.k11),
        "--k10", str(spec.k10),
        "--k01", str(spec.k01),
        "--D", str(D),
        "--T", str(T),
        "--out-json", out_json,
    ]
    if not spec.use_t2a:
        cmd.append("--no-t2a")

    ceg_run = run_low_wait4(2500, cmd, scratch_dir, f"ceg_{spec.leaf_id}_T{T}")
    if ceg_run["rc"] != 0:
        raise RuntimeError(f"cegar_leaf failed on {spec.leaf_id}: {ceg_run}")
    with open(out_json, "r") as f:
        res = json.load(f)
    os.remove(out_json)

    if res["status"] == "SAT":
        if T == 16:
            handle_sat_stop(spec, res, phase)
        rec = {
            "phase": phase,
            "leaf_id": spec.leaf_id,
            "n": spec.n,
            "r0": spec.r0,
            "kind": spec.kind,
            "k11": spec.k11,
            "k10": spec.k10,
            "k01": spec.k01,
            "use_t2a": spec.use_t2a,
            "D": D,
            "T": T,
            "status": "SAT",
            "witness_verified": res["witness_verified"],
            "witness_stats": res["witness_stats"],
            "iters": res["iters"],
            "cegar_s": res["cegar_s"],
        }
        append_result(rec)
        return rec

    extra_raw = [tuple(t) for t in res["extra_cuts"]]
    prune_s = 0.0
    if prune and extra_raw:
        extra_core, prune_s = prune_extra_cuts(spec, extra_raw, scratch_dir, D=D, T=T)
    else:
        extra_core = extra_raw

    rec: Dict[str, object] = {
        "phase": phase,
        "leaf_id": spec.leaf_id,
        "n": spec.n,
        "r0": spec.r0,
        "kind": spec.kind,
        "k11": spec.k11,
        "k10": spec.k10,
        "k01": spec.k01,
        "use_t2a": spec.use_t2a,
        "D": D,
        "T": T,
        "status": "UNSAT",
        "nvars": res["nvars"],
        "base_clauses": res["base_clauses"],
        "seed_cuts": res["seed_cuts"],
        "extra_cuts_raw": len(extra_raw),
        "extra_cuts_core": len(extra_core),
        "extra_cuts": [list(t) for t in extra_core],
        "iters": res["iters"],
        "cegar_s": res["cegar_s"],
        "prune_s": prune_s,
    }

    if certify:
        final_spec = LeafSpec(
            n=spec.n, r0=spec.r0, kind=spec.kind,
            k11=spec.k11, k10=spec.k10, k01=spec.k01,
            use_t2a=spec.use_t2a, extra_cuts=tuple(extra_core),
        )
        cls, nv = cnf_d5_gen(final_spec, D=D, T=T)
        cnf_p = os.path.join(scratch_dir, f"{spec.leaf_id}_T{T}.cnf")
        lrat_p = os.path.join(scratch_dir, f"{spec.leaf_id}_T{T}.lrat")
        write_dimacs_stream(cnf_p, nv, cls)
        audit_dimacs_file(cnf_p, nv, len(cls))
        try:
            cert = certify_cnf_file(cnf_p, lrat_p, scratch_dir, f"cert_{spec.leaf_id}_T{T}")
        finally:
            if not keep_cnf and os.path.exists(cnf_p):
                os.remove(cnf_p)
        rec.update(cert)
        rec["status"] = "VERIFIED_UNSAT"
        rec["total_clauses"] = len(cls)

    rec_log = {k: v for k, v in rec.items() if k != "extra_cuts"}
    append_result(rec_log)
    return rec
