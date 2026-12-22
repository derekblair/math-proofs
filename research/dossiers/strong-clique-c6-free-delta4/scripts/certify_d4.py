#!/usr/bin/env python3
"""
Certify all Lean-emitted D4T12 CNFs (and verify D4T11 SAT non-vacuity)
via CaDiCaL binary LRAT (--lrat=true --binary=true) + cake_lpr_safe.
"""
import os
import json
import time
import hashlib
import subprocess
from audit_cases import audit

CNF_DIR = "/workspace/research/STRC6/d4/cnf"
LRAT_DIR = "/workspace/research/STRC6/d4/lrat"
CADICAL = "/workspace/tools/sms/cadical_sms/build/cadical"
CAKE_LPR = "/workspace/tools/cake_lpr/cake_lpr_safe"

def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()

def main():
    os.makedirs(LRAT_DIR, exist_ok=True)
    # 1. Verify D4T11 non-vacuity on Lean-emitted CNF
    t11_cnf = os.path.join(CNF_DIR, "D4T11_n8_r5.cnf")
    assert os.path.exists(t11_cnf), f"Missing {t11_cnf}"
    t11_res = subprocess.run([CADICAL, t11_cnf], capture_output=True, text=True, check=False)
    assert t11_res.returncode == 10 and "s SATISFIABLE" in t11_res.stdout, (
        f"D4T11 expected SAT (rc=10), got rc={t11_res.returncode}: {t11_res.stdout[-300:]}"
    )
    print(f"D4T11_n8_r5.cnf sha256={sha256_file(t11_cnf)} -> s SATISFIABLE (rc=10)", flush=True)

    # 2. Certify all 34 D4T12 cases
    cases = audit(4, 12)
    results = []
    total_lrat_bytes = 0
    total_solve_s = 0.0
    total_cake_s = 0.0
    for n, r0 in cases:
        cnf_path = os.path.join(CNF_DIR, f"D4T12_n{n}_r{r0}.cnf")
        lrat_path = os.path.join(LRAT_DIR, f"D4T12_n{n}_r{r0}.lrat")
        assert os.path.exists(cnf_path), f"Missing Lean-emitted {cnf_path}"

        t0 = time.time()
        sol = subprocess.run(
            [CADICAL, "-q", "--lrat=true", "--binary=true", cnf_path, lrat_path],
            capture_output=True, text=True, check=False
        )
        t_solve = time.time() - t0
        assert sol.returncode == 20 and "s UNSATISFIABLE" in sol.stdout, (
            f"Solver failed on {cnf_path}: rc={sol.returncode}, out={sol.stdout}"
        )

        t1 = time.time()
        ck = subprocess.run([CAKE_LPR, cnf_path, lrat_path], capture_output=True, text=True, check=False)
        t_cake = time.time() - t1
        assert ck.returncode == 0 and ck.stdout.strip().endswith("s VERIFIED UNSAT"), (
            f"cake_lpr failed on {cnf_path}: rc={ck.returncode}, out={ck.stdout}, err={ck.stderr}"
        )

        lrat_sz = os.path.getsize(lrat_path)
        total_lrat_bytes += lrat_sz
        total_solve_s += t_solve
        total_cake_s += t_cake
        row = {
            "n": n, "r0": r0,
            "cnf": cnf_path,
            "cnf_sha256": sha256_file(cnf_path),
            "lrat": lrat_path,
            "lrat_bytes": lrat_sz,
            "lrat_sha256": sha256_file(lrat_path),
            "solve_s": round(t_solve, 3),
            "cake_s": round(t_cake, 3),
            "verdict": "s VERIFIED UNSAT",
        }
        results.append(row)
        print(f"  (n={n:2d}, r0={r0}): solve={t_solve:5.2f}s cake={t_cake:5.2f}s "
              f"lrat={lrat_sz/1024:7.1f}KB s VERIFIED UNSAT", flush=True)

    manifest = {
        "d4t11_cnf": t11_cnf,
        "d4t11_sha256": sha256_file(t11_cnf),
        "d4t11_verdict": "s SATISFIABLE",
        "num_cases": len(results),
        "total_lrat_bytes": total_lrat_bytes,
        "total_solve_s": round(total_solve_s, 3),
        "total_cake_s": round(total_cake_s, 3),
        "cases": results,
    }
    with open("/workspace/research/STRC6/d4/cert_manifest.json", "w") as f:
        json.dump(manifest, f, indent=2)
    print(f"\nALL {len(results)}/34 CASES: s VERIFIED UNSAT! "
          f"total_lrat={total_lrat_bytes/(1<<20):.2f} MB, solve={total_solve_s:.2f}s, cake={total_cake_s:.2f}s")

if __name__ == "__main__":
    main()
