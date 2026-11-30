#!/usr/bin/env python3
"""
Generate Gate 0B pilot CNFs (with PySAT CEGAR cuts) under /tmp/D6PILOT/.
Executed via `$RUN 250 python3 -B .../pilot_gen.py` per Errata E6.
"""

import json
import os
import sys

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")
sys.path.insert(0, "/workspace/research/STRC6/d6sat/pilot")

from cegar_leaf import solve_cegar_leaf
from d6_serializer import LeafSpecD6, cnf_d6_gen, write_dimacs_stream, audit_dimacs_file
from pilot_spec import PILOT_JOBS

PILOT_DIR = "/tmp/D6PILOT"
CNF_DIR = os.path.join(PILOT_DIR, "cnf")
CUT_DIR = os.path.join(PILOT_DIR, "cuts")


def main() -> None:
    os.makedirs(CNF_DIR, exist_ok=True)
    os.makedirs(CUT_DIR, exist_ok=True)

    meta = {}
    for job in PILOT_JOBS:
        res = solve_cegar_leaf(job.spec, D=6, T=job.T, max_per_round=50)
        extra_cuts = [tuple(t) for t in res["extra_cuts"]]
        full_spec = LeafSpecD6(
            n=job.spec.n, r0=job.spec.r0, kind=job.spec.kind,
            k11=job.spec.k11, k10=job.spec.k10, k01=job.spec.k01,
            use_t2m=job.spec.use_t2m, extra_cuts=tuple(extra_cuts),
        )
        cls, nv = cnf_d6_gen(full_spec, D=6, T=job.T)

        if job.is_sat_ctrl:
            assert res["status"] == "SAT" and res["witness_verified"], (
                f"SAT control {job.job_id} failed in CEGAR: {res}"
            )
            cnf_p = os.path.join(CNF_DIR, f"{job.job_id}.cnf")
            write_dimacs_stream(cnf_p, nv, cls)
            audit_dimacs_file(cnf_p, nv, len(cls))
            with open(os.path.join(CUT_DIR, f"{job.job_id}_raw_cuts.json"), "w") as f:
                json.dump(res["extra_cuts"], f)
        else:
            if res["status"] == "SAT":
                raise RuntimeError(f"UNEXPECTED SAT IN T=21 PILOT {job.job_id}: {res}")
            if job.need_drat is not None and len(extra_cuts) > 0:
                cnf_raw = os.path.join(CNF_DIR, f"{job.job_id}_raw.cnf")
                write_dimacs_stream(cnf_raw, nv, cls)
                audit_dimacs_file(cnf_raw, nv, len(cls))
                with open(os.path.join(CUT_DIR, f"{job.job_id}_raw_cuts.json"), "w") as f:
                    json.dump(res["extra_cuts"], f)
            else:
                cnf_p = os.path.join(CNF_DIR, f"{job.job_id}.cnf")
                write_dimacs_stream(cnf_p, nv, cls)
                audit_dimacs_file(cnf_p, nv, len(cls))

        meta[job.job_id] = {
            "order": job.order,
            "cegar_status": res["status"],
            "nvars": nv,
            "base_clauses": res["base_clauses"],
            "total_clauses": len(cls),
            "seed_cuts": res["seed_cuts"],
            "extra_cuts_raw": len(extra_cuts),
            "cegar_iters": res["iters"],
            "cegar_s": res["cegar_s"],
        }
        print(
            f"  [GEN {job.order:2d}/18] {job.job_id:16s}: status={res['status']} "
            f"vars={nv} base={res['base_clauses']} raw_cuts={len(extra_cuts)} ({res['cegar_s']}s)",
            flush=True,
        )

    with open(os.path.join(PILOT_DIR, "pilot_gen_meta.json"), "w") as f:
        json.dump(meta, f, indent=2)


if __name__ == "__main__":
    main()
