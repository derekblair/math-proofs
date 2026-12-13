#!/usr/bin/env python3
"""
Gate 0B Pilot Runner (J01..J18 strictly sequentially via run_low_d6.sh).
Follows PLAN_D6_v2 §6 + Errata E1/E6 + BRIEF_D6BUILD.md.
Generates STRC6/d6sat/PILOT_REPORT.md.
"""

import json
import os
import sys
import time
from typing import Dict, List

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")
sys.path.insert(0, "/workspace/research/STRC6/d6sat/pilot")

from cegar_leaf import _canon_c6, decode_graph_d6, find_c6_mitm, select_batch
from d6_checker import parse_cadical_model, verify_witness
from d6_harness import (
    CADICAL_BIN,
    DRAT_TRIM_BIN,
    certify_cnf_file,
    run_low_wait4,
)
from d6_serializer import (
    C6Tuple,
    LeafSpecD6,
    anchor_c6_tuples_d6,
    audit_dimacs_file,
    c6_cut_clause,
    cnf_d6_gen,
    valid_c6_tuple,
    write_dimacs_stream,
)
from pilot_spec import PILOT_JOBS, PilotJob

PILOT_DIR = "/tmp/D6PILOT"
CNF_DIR = os.path.join(PILOT_DIR, "cnf")
CUT_DIR = os.path.join(PILOT_DIR, "cuts")
DRAT_DIR = os.path.join(PILOT_DIR, "drat")
LRAT_DIR = os.path.join(PILOT_DIR, "lrat")
XZ_DIR = os.path.join(PILOT_DIR, "lrat_xz")
PILOT_GEN_PY = "/workspace/research/STRC6/d6sat/pilot/pilot_gen.py"
REPORT_MD = "/workspace/research/STRC6/d6sat/PILOT_REPORT.md"


def run_drat_prune_pilot(job: PilotJob, raw_cuts: List[C6Tuple]) -> Dict[str, object]:
    """Prune raw cuts for a pilot UNSAT leaf using cadical + drat-trim -c."""
    raw_cnf = os.path.join(CNF_DIR, f"{job.job_id}_raw.cnf")
    drat_p = os.path.join(DRAT_DIR, f"{job.job_id}.drat")
    core_p = os.path.join(DRAT_DIR, f"{job.job_id}.core")
    final_cnf = os.path.join(CNF_DIR, f"{job.job_id}.cnf")

    try:
        cad = run_low_wait4(
            int(job.need_drat),
            [CADICAL_BIN, "-q", "--binary=true", raw_cnf, drat_p],
            DRAT_DIR, f"{job.job_id}_drat_cad", "Gate0B", f"{job.job_id}:drat_cad",
        )
        if cad["rc"] != 20 or "s UNSATISFIABLE" not in str(cad["stdout"]):
            raise RuntimeError(f"DRAT cadical failed on {job.job_id}: {cad}")

        dt = run_low_wait4(
            int(job.need_drat),
            [DRAT_TRIM_BIN, raw_cnf, drat_p, "-c", core_p],
            DRAT_DIR, f"{job.job_id}_drat_trim", "Gate0B", f"{job.job_id}:drat_trim",
        )
        if dt["rc"] != 0 or "s VERIFIED" not in str(dt["stdout"]):
            raise RuntimeError(f"drat-trim failed on {job.job_id}: {dt}")

        extra_map = {tuple(sorted(c6_cut_clause(job.spec.n, t))): t for t in raw_cuts}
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

        pruned_spec = LeafSpecD6(
            n=job.spec.n, r0=job.spec.r0, kind=job.spec.kind,
            k11=job.spec.k11, k10=job.spec.k10, k01=job.spec.k01,
            use_t2m=job.spec.use_t2m, extra_cuts=tuple(pruned),
        )
        cls, nv = cnf_d6_gen(pruned_spec, D=6, T=job.T)
        write_dimacs_stream(final_cnf, nv, cls)
        audit_dimacs_file(final_cnf, nv, len(cls))
        return {
            "drat_cad_rc": cad["rc"],
            "drat_cad_rss_mb": cad["rss_mb"],
            "drat_trim_rc": dt["rc"],
            "drat_trim_rss_mb": dt["rss_mb"],
            "core_cuts": len(pruned),
        }
    finally:
        for p in (raw_cnf, drat_p, core_p):
            if os.path.exists(p):
                os.remove(p)


def main() -> None:
    for d in (CNF_DIR, CUT_DIR, DRAT_DIR, LRAT_DIR, XZ_DIR):
        os.makedirs(d, exist_ok=True)

    # Step 0: Run pilot_gen.py via $RUN 250 per Errata E6
    print("=== Gate 0B Step 0: Generating pilot CNFs via $RUN 250 pilot_gen.py ===", flush=True)
    gen_res = run_low_wait4(
        250,
        ["python3", "-B", PILOT_GEN_PY],
        PILOT_DIR, "pilot_gen", "Gate0B", "pilot_gen.py",
    )
    print(gen_res["stdout"], end="", flush=True)
    if gen_res["rc"] != 0:
        raise RuntimeError(f"pilot_gen.py failed: rc={gen_res['rc']}\n{gen_res['stderr']}")

    with open(os.path.join(PILOT_DIR, "pilot_gen_meta.json"), "r") as f:
        gen_meta = json.load(f)

    # Check total .cnf bytes across generated files
    sat_recs: List[Dict[str, object]] = []
    unsat_recs: List[Dict[str, object]] = []
    f1_triggers: List[str] = []
    f2_triggers: List[str] = []
    go_ok = True
    fail_reasons: List[str] = []

    print("\n=== Gate 0B Step 1: Running J01..J18 strictly sequentially via run_low_d6.sh ===", flush=True)
    for job in PILOT_JOBS:
        if job.is_sat_ctrl:
            cnf_p = os.path.join(CNF_DIR, f"{job.job_id}.cnf")
            out_p = os.path.join(PILOT_DIR, f"{job.job_id}.out")
            raw_cut_json = os.path.join(CUT_DIR, f"{job.job_id}_raw_cuts.json")
            extra_cuts: List[C6Tuple] = []
            if os.path.exists(raw_cut_json):
                with open(raw_cut_json, "r") as f:
                    extra_cuts = [tuple(t) for t in json.load(f)]
            seen_cuts = {_canon_c6(t) for t in anchor_c6_tuples_d6(job.spec)} | {_canon_c6(t) for t in extra_cuts}

            vw_ok = False
            vw_errs: List[str] = []
            vw_stats: Dict[str, object] = {}
            res: Dict[str, object] = {}
            ok_sat = False
            all_sat_run_lines: List[str] = []
            all_sat_tiny_lines: List[str] = []
            rounds = 0

            for rnd in range(1, 61):
                rounds = rnd
                res = run_low_wait4(
                    int(job.need_sat),
                    [CADICAL_BIN, cnf_p],
                    PILOT_DIR, f"{job.job_id}_r{rnd}", "Gate0B",
                    job.job_id if rnd == 1 else f"{job.job_id}:r{rnd}",
                    keep_stdout_path=out_p,
                )
                all_sat_run_lines.extend(res["run_low_lines"])
                all_sat_tiny_lines.extend(res["tinycap_lines"])
                ok_sat = (res["rc"] == 10 and "s SATISFIABLE" in str(res["stdout"]))
                if not ok_sat:
                    break
                model = parse_cadical_model(str(res["stdout"]))
                adj, edges, clique = decode_graph_d6(job.spec.n, job.spec.r0, model)
                vw_ok, vw_errs, vw_stats = verify_witness(
                    job.spec.n, job.spec.r0, 6, job.T, edges, clique,
                    check_hmin_nbhd=False, check_sb1=True, check_sb2=True,
                    check_min_deg=(job.spec.kind == "light"),
                    expected_profile=(
                        (job.spec.k11, job.spec.k10, job.spec.k01) if job.spec.kind == "light" else None
                    ),
                )
                if vw_ok:
                    break
                cycs = find_c6_mitm(job.spec.n, adj, limit=500)
                if not cycs:
                    break
                batch = select_batch(cycs, seen_cuts, 50)
                if not batch:
                    break
                for cyc in batch:
                    assert valid_c6_tuple(job.spec.n, cyc)
                    seen_cuts.add(cyc)
                    extra_cuts.append(cyc)
                full_sp = LeafSpecD6(
                    n=job.spec.n, r0=job.spec.r0, kind=job.spec.kind,
                    k11=job.spec.k11, k10=job.spec.k10, k01=job.spec.k01,
                    use_t2m=job.spec.use_t2m, extra_cuts=tuple(extra_cuts),
                )
                cls, nv = cnf_d6_gen(full_sp, D=6, T=job.T)
                write_dimacs_stream(cnf_p, nv, cls)
                audit_dimacs_file(cnf_p, nv, len(cls))

            if not ok_sat or not vw_ok:
                go_ok = False
                fail_reasons.append(f"{job.job_id}: rc={res.get('rc')}, verify_witness={vw_ok}, errs={vw_errs}")
            rec = {
                "order": job.order,
                "job_id": job.job_id,
                "rc": res["rc"],
                "wall_s": res["wall_s"],
                "rss_mb": res["rss_mb"],
                "rounds": rounds,
                "final_extra_cuts": len(extra_cuts),
                "tinycap_lines": all_sat_tiny_lines,
                "run_low_lines": all_sat_run_lines,
                "verify_witness": vw_ok,
                "verify_errors": vw_errs,
                "stats": vw_stats,
                "cnf_bytes": os.path.getsize(cnf_p),
            }
            sat_recs.append(rec)
            print(
                f"  [{job.order:2d}/18] {job.job_id:16s}: rc={res['rc']} rounds={rounds} cuts={len(extra_cuts)} "
                f"wall={res['wall_s']}s rss={res['rss_mb']}MB verify_witness={vw_ok} "
                f"|E|={vw_stats.get('num_edges')} |C|={vw_stats.get('clique_size')}",
                flush=True,
            )
        else:
            prune_info: Dict[str, object] = {"core_cuts": 0}
            raw_cut_json = os.path.join(CUT_DIR, f"{job.job_id}_raw_cuts.json")
            if job.need_drat is not None and os.path.exists(raw_cut_json):
                with open(raw_cut_json, "r") as f:
                    raw_cuts = [tuple(t) for t in json.load(f)]
                prune_info = run_drat_prune_pilot(job, raw_cuts)
            elif not os.path.exists(os.path.join(CNF_DIR, f"{job.job_id}.cnf")):
                # 0 raw cuts but need_drat set -> _raw.cnf wouldn't exist due to len(extra_cuts)>0 check
                raise FileNotFoundError(f"Missing CNF for {job.job_id}")

            cnf_p = os.path.join(CNF_DIR, f"{job.job_id}.cnf")
            lrat_p = os.path.join(LRAT_DIR, f"{job.job_id}.lrat")
            xz_p = os.path.join(XZ_DIR, f"{job.job_id}.lrat.xz")
            cad_out_p = os.path.join(LRAT_DIR, f"{job.job_id}.cad.out")
            cake_out_p = os.path.join(LRAT_DIR, f"{job.job_id}.cake.out")

            cert = certify_cnf_file(
                cnf_p, lrat_p, LRAT_DIR, job.job_id, "Gate0B", job.job_id,
                need_lrat=int(job.need_lrat), need_cake=int(job.need_cake),
                keep_xz_path=xz_p, cad_out_path=cad_out_p, cake_out_path=cake_out_p,
            )
            total_wall = round(float(cert["lrat_wall_s"]) + float(cert["cake_wall_s"]), 3)
            cake_rss = float(cert["cake_rss_mb"])
            lrat_mb = float(cert["lrat_mb"])

            if cert["cad_rc"] != 20 or cert["cake_rc"] != 0 or not str(cert["cake_stdout"]).endswith("s VERIFIED UNSAT"):
                go_ok = False
                fail_reasons.append(f"{job.job_id}: cad_rc={cert['cad_rc']} cake_rc={cert['cake_rc']}")
            if cake_rss > 700.0 or lrat_mb > 12.0:
                if job.job_id in ("J10_P9_corr", "J12_P9b_maxcl"):
                    f2_triggers.append(f"{job.job_id}: cake_rss={cake_rss}MB, lrat={lrat_mb}MB")
                else:
                    f1_triggers.append(f"{job.job_id}: cake_rss={cake_rss}MB, lrat={lrat_mb}MB")

            rec = {
                "order": job.order,
                "job_id": job.job_id,
                "core_cuts": prune_info["core_cuts"],
                "raw_cuts": gen_meta[job.job_id]["extra_cuts_raw"],
                **cert,
                "total_wall_s": total_wall,
                "drat_info": prune_info,
            }
            unsat_recs.append(rec)
            print(
                f"  [{job.order:2d}/18] {job.job_id:16s}: cad_rc={cert['cad_rc']} cake_rc={cert['cake_rc']} "
                f"lrat={lrat_mb:.3f}MiB xz={cert['lrat_xz_bytes']/(1<<20):.3f}MiB "
                f"cad_rss={cert['cad_rss_mb']}MB cake_rss={cake_rss}MB "
                f"wall=({cert['lrat_wall_s']}+{cert['cake_wall_s']})s core_cuts={prune_info['core_cuts']}",
                flush=True,
            )

    cnf_total_mb = sum(os.path.getsize(os.path.join(CNF_DIR, fn)) for fn in os.listdir(CNF_DIR) if fn.endswith(".cnf")) / (1 << 20)
    xz_total_mb = sum(os.path.getsize(os.path.join(XZ_DIR, fn)) for fn in os.listdir(XZ_DIR) if fn.endswith(".lrat.xz")) / (1 << 20)

    if not go_ok:
        verdict = f"BLOCKED: Gate 0B failed: {'; '.join(fail_reasons)}"
    elif f2_triggers:
        verdict = f"TRIGGER F2: {'; '.join(f2_triggers)}"
    elif f1_triggers:
        verdict = f"TRIGGER F1: {'; '.join(f1_triggers)}"
    else:
        verdict = "GO (all 5 SAT controls verify_witness=OK, all 13 UNSAT cake_rc=0 s VERIFIED UNSAT, all cake_rss <= 700 MB and raw LRAT <= 12 MiB)"

    # Write PILOT_REPORT.md
    lines = [
        "# Gate 0B Pilot Report (`STRC6/d6sat/PILOT_REPORT.md`)\n",
        f"- **Date:** {time.strftime('%F %T %Z')}",
        f"- **Runner:** `/workspace/research/STRC6/d6sat/run_low_d6.sh` (log `/tmp/D6SAT/run_low_d6.log`)",
        f"- **pilot_gen.py (`$RUN 250`):** `rc={gen_res['rc']}`, `wall={gen_res['wall_s']}s`, `rss={gen_res['rss_mb']}MB`",
        f"- **Disk under `/tmp/D6PILOT/`:** `.cnf` sum = `{cnf_total_mb:.2f} MiB`, `.lrat.xz` sum = `{xz_total_mb:.2f} MiB`",
        f"- **Verdict:** **{verdict}**\n",
        "## Part A — 5 SAT Non-Vacuity Controls\n",
        "| # | Job ID | rc | Wall | Peak RSS (`wait4`) | `tinycap` / `run_low_d6.log` | `verify_witness` | Stats |",
        "|---:|---|---:|---:|---:|---|---|---|",
    ]
    for r in sat_recs:
        tiny_txt = "; ".join(r["tinycap_lines"]) if r["tinycap_lines"] else "none (clean)"
        st = r["stats"]
        st_txt = f"|E|={st.get('num_edges')}, |C|={st.get('clique_size')}, prof={st.get('profile_k11_k10_k01')}"
        lines.append(
            f"| {r['order']} | `{r['job_id']}` | {r['rc']} | {r['wall_s']:.2f}s | {r['rss_mb']:.2f} MB | {tiny_txt} | `{r['verify_witness']}` | {st_txt} |"
        )

    lines.extend([
        "",
        "## Part B — 13 UNSAT LRAT + `cake_lpr_safe` Pilot Jobs\n",
        "| # | Job ID | Raw/Core Cuts | `cadical` rc / wall / RSS | `cake_lpr` rc / wall / RSS | Raw LRAT | `.lrat.xz` | `tinycap` / `run_low_d6.log` |",
        "|---:|---|---:|---|---|---:|---:|---|",
    ])
    for r in unsat_recs:
        tiny_txt = "; ".join(r["cad_tinycap_lines"] + r["cake_tinycap_lines"]) or "none (clean)"
        lines.append(
            f"| {r['order']} | `{r['job_id']}` | {r['raw_cuts']}/{r['core_cuts']} | "
            f"`rc={r['cad_rc']}` / {r['lrat_wall_s']:.2f}s / {r['cad_rss_mb']:.2f} MB | "
            f"`rc={r['cake_rc']}` / {r['cake_wall_s']:.2f}s / {r['cake_rss_mb']:.2f} MB | "
            f"{r['lrat_mb']:.3f} MiB | {r['lrat_xz_bytes']/(1<<20):.3f} MiB | {tiny_txt} |"
        )

    lines.extend([
        "",
        "## Verbatim `run_low_d6.log` Excerpt (Gate 0B)\n",
        "```text",
    ])
    for r in sat_recs:
        for ln in r["run_low_lines"]:
            lines.append(ln)
    for r in unsat_recs:
        for ln in r["cad_run_low_lines"] + r["cake_run_low_lines"]:
            lines.append(ln)
    lines.append("```")

    with open(REPORT_MD, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")

    with open(os.path.join(PILOT_DIR, "pilot_results.json"), "w") as f:
        json.dump({"verdict": verdict, "sat": sat_recs, "unsat": unsat_recs}, f, indent=2)

    print(f"\nGate 0B Verdict: {verdict}", flush=True)
    if not go_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
