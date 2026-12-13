#!/usr/bin/env python3
"""
Phase 3 Independent Re-Encoding Verification (Outside Formal TCB):
Completely independent Python encoder using Binary Totalizer cardinality
constraints (for both maxDeg <= 6 and |C| >= T and minDeg >= max(1, r0 - 6))
and Suffix-SB2 (lex-descending in reversed S order) on:
- All 392 Stage 3b+ UNSAT leaves (CEGAR + CaDiCaL LRAT + cake_lpr_safe via run_low_d6.sh)
- 3 k10 < k01 mirrored profile leaves (CaDiCaL LRAT + cake_lpr_safe)
- 5 SAT non-vacuity controls (k11=0,1,2,3 + unsplit; verify_witness OK)
All temporary CNFs/LRATs live strictly under /tmp/D6SAT/reenc/.
"""

import json
import os
import sys
import time
from typing import Dict, List, Sequence, Tuple

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")
from cegar_leaf import decode_graph_d6, find_c6_mitm, select_batch, _canon_c6
from d6_checker import parse_cadical_model, verify_witness
from d6_harness import CADICAL_BIN, certify_cnf_file, run_low_wait4
from d6_serializer import C6Tuple, LeafSpecD6, write_dimacs_stream
from d6_specs import build_stage3b_specs
from pysat.solvers import Solver

REENC_DIR = "/tmp/D6SAT/reenc"
CACHE_PATH = os.path.join(REENC_DIR, "reenc_cache.json")


def ev(n: int, u: int, v: int) -> int:
    return (u * n + v + 1) if u < v else (v * n + u + 1)


def cv(n: int, u: int, v: int) -> int:
    return n * n + ev(n, u, v)


def totalizer_at_most(lits: Sequence[int], k: int, next_var: int) -> Tuple[List[List[int]], int]:
    """Bailleux-Boufkhad Totalizer for sum(lits) <= k."""
    m = len(lits)
    if k >= m:
        return [], next_var
    if k <= 0:
        return ([[-l] for l in lits] if k == 0 else [[]]), next_var

    clauses: List[List[int]] = []

    def build(xs: Sequence[int]) -> Tuple[List[int], int]:
        nonlocal next_var
        lx = len(xs)
        if lx == 1:
            return [xs[0]], 1
        mid = lx // 2
        lv, lcap = build(xs[:mid])
        rv, rcap = build(xs[mid:])
        ocap = min(k, lx)
        ov = [next_var + i for i in range(ocap)]
        next_var += ocap
        for a in range(1, lcap + 1):
            if a <= ocap:
                clauses.append([-lv[a - 1], ov[a - 1]])
        for b in range(1, rcap + 1):
            if b <= ocap:
                clauses.append([-rv[b - 1], ov[b - 1]])
        for a in range(1, lcap + 1):
            for b in range(1, rcap + 1):
                s = a + b
                if s <= k:
                    clauses.append([-lv[a - 1], -rv[b - 1], ov[s - 1]])
                elif s == k + 1:
                    clauses.append([-lv[a - 1], -rv[b - 1]])
        return ov, ocap

    build(lits)
    return clauses, next_var


def totalizer_at_least(lits: Sequence[int], k: int, next_var: int) -> Tuple[List[List[int]], int]:
    """Exact dual: sum(lits) >= k iff sum(-l for l in lits) <= len(lits) - k."""
    if k <= 0:
        return [], next_var
    if k > len(lits):
        return [[]], next_var
    return totalizer_at_most([-l for l in lits], len(lits) - k, next_var)


def suffix_lex_ge(xs: Sequence[int], ys: Sequence[int], next_var: int) -> Tuple[List[List[int]], int]:
    """Independent equality-chain lex_ge for reversed/suffix column order."""
    m = len(xs)
    if m == 0:
        return [], next_var
    cl: List[List[int]] = []
    # eq_k <-> (xs[k] == ys[k]), p_k <-> prefix_{<=k} equal
    pvars: List[int] = []
    for k, (x, y) in enumerate(zip(xs, ys)):
        if k == 0:
            cl.append([x, -y])
        else:
            cl.append([-pvars[-1], x, -y])
        if k + 1 < m:
            eq = next_var
            next_var += 1
            cl.append([-eq, -x, y])
            cl.append([-eq, x, -y])
            cl.append([eq, x, y])
            cl.append([eq, -x, -y])
            if k == 0:
                pvars.append(eq)
            else:
                pk = next_var
                next_var += 1
                cl.append([-pk, pvars[-1]])
                cl.append([-pk, eq])
                cl.append([pk, -pvars[-1], -eq])
                pvars.append(pk)
    return cl, next_var


def reencode_cnf(
    spec: LeafSpecD6, D: int = 6, T: int = 21, extra_cuts: Sequence[C6Tuple] = ()
) -> Tuple[List[List[int]], int]:
    n, r0 = spec.n, spec.r0
    cl: List[List[int]] = [[ev(n, 0, 1)], [cv(n, 0, 1)]]
    cp = [(u, v) for u in range(r0) for v in range(u + 1, n)]
    for s in range(max(0, r0 - 2)):
        cl.append([ev(n, 0, 2 + s), ev(n, 1, 2 + s)])
    for o in range(max(0, n - r0)):
        cl.append([-ev(n, 0, r0 + o)])
        cl.append([-ev(n, 1, r0 + o)])
    for u, v in cp:
        cl.append([-cv(n, u, v), ev(n, u, v)])
    for o in range(max(0, n - r0)):
        cl.append([cv(n, 2 + s, r0 + o) for s in range(max(0, r0 - 2))])
    for s in range(max(0, r0 - 2)):
        cl.append([cv(n, 2 + s, w) for w in range(n) if w != 2 + s])
    for i in range(len(cp)):
        a, b = cp[i]
        for j in range(i + 1, len(cp)):
            x, y = cp[j]
            if a != x and a != y and b != x and b != y:
                cl.append([-cv(n, a, b), -cv(n, x, y), ev(n, a, x), ev(n, a, y), ev(n, b, x), ev(n, b, y)])
    for s in range(max(0, r0 - 3)):
        cl.append([ev(n, 0, 2 + s), -ev(n, 0, 3 + s)])
        cl.append([-ev(n, 0, 2 + s), -ev(n, 0, 3 + s), ev(n, 1, 2 + s), -ev(n, 1, 3 + s)])

    top = 2 * n * n + 1
    deg_lits = [
        [ev(n, u, v) for v in range(n) if v != u and not ((u < 2 and v >= r0) or (v < 2 and u >= r0))]
        for u in range(n)
    ]
    for u in range(n):
        c, top = totalizer_at_most(deg_lits[u], D, top)
        cl.extend(c)
    c, top = totalizer_at_least([cv(n, u, v) for u, v in cp], T, top)
    cl.extend(c)

    # Suffix-SB2 on O: reversed S column order!
    rev_s = [2 + s for s in reversed(range(max(0, r0 - 2)))]
    for o in range(max(0, n - r0 - 1)):
        xs = [ev(n, s, r0 + o) for s in rev_s]
        ys = [ev(n, s, r0 + o + 1) for s in rev_s]
        c, top = suffix_lex_ge(xs, ys, top)
        cl.extend(c)

    if spec.kind in ("light", "r12Light"):
        k11 = 0 if spec.kind == "r12Light" else spec.k11
        k10 = (D - 1) if spec.kind == "r12Light" else spec.k10
        k01 = (D - 1) if spec.kind == "r12Light" else spec.k01
        for i in range(k11):
            cl.append([ev(n, 0, 2 + i)])
            cl.append([ev(n, 1, 2 + i)])
        for i in range(k10):
            cl.append([ev(n, 0, 2 + k11 + i)])
            cl.append([-ev(n, 1, 2 + k11 + i)])
        for i in range(k01):
            cl.append([-ev(n, 0, 2 + k11 + k10 + i)])
            cl.append([ev(n, 1, 2 + k11 + k10 + i)])
        d_min = max(1, r0 - D)
        for u in range(n):
            c, top = totalizer_at_least(deg_lits[u], d_min, top)
            cl.extend(c)
        if spec.kind == "light" and k11 >= 1:
            s11 = [2 + i for i in range(k11)]
            s10 = [2 + k11 + i for i in range(k10)]
            s01 = [2 + k11 + k10 + i for i in range(k01)]
            for o in range(r0, n):
                for a in s10:
                    for b in s01:
                        cl.append([-ev(n, o, a), -ev(n, o, b)])
                if k11 >= 2:
                    for a in s10:
                        for b in s11:
                            cl.append([-ev(n, o, a), -ev(n, o, b)])
                    for a in s01:
                        for b in s11:
                            cl.append([-ev(n, o, a), -ev(n, o, b)])
                if k11 >= 3:
                    for idx_a in range(len(s11)):
                        for idx_b in range(idx_a + 1, len(s11)):
                            cl.append([-ev(n, o, s11[idx_a]), -ev(n, o, s11[idx_b])])
        if spec.kind == "r12Light":
            for u, v in cp:
                for w in range(n):
                    if w != u and w != v and not ((u < 2 and w >= r0) or (v < 2 and w >= r0)):
                        cl.append([-cv(n, u, v), -ev(n, u, w), -ev(n, v, w)])

    # Upfront anchor cuts + any CEGAR cuts
    s_verts = list(range(2, r0))
    so_verts = list(range(2, n))
    if spec.kind == "unsplit":
        for a in s_verts:
            for b in s_verts:
                if a != b:
                    for u in so_verts:
                        if u != a and u != b:
                            for v in so_verts:
                                if v not in (a, b, u):
                                    cl.append([-ev(n, 0, a), -ev(n, a, u), -ev(n, u, v), -ev(n, v, b), -ev(n, b, 1), -ev(n, 1, 0)])
    else:
        k11 = 0 if spec.kind == "r12Light" else spec.k11
        k10 = (D - 1) if spec.kind == "r12Light" else spec.k10
        k01 = (D - 1) if spec.kind == "r12Light" else spec.k01
        n0 = list(range(2, 2 + k11 + k10))
        n1 = list(range(2, 2 + k11)) + list(range(2 + k11 + k10, 2 + k11 + k10 + k01))
        for a0 in n0:
            for a1 in n1:
                if a0 != a1:
                    for u in so_verts:
                        if u != a0 and u != a1:
                            for v in so_verts:
                                if v not in (a0, a1, u):
                                    cl.append([-ev(n, 0, a0), -ev(n, a0, u), -ev(n, u, v), -ev(n, v, a1), -ev(n, a1, 1), -ev(n, 1, 0)])
        for z, nz in ((0, n0), (1, n1)):
            for i in range(len(nz)):
                for j in range(i + 1, len(nz)):
                    a, b = nz[i], nz[j]
                    rem = [s for s in s_verts if s != a and s != b]
                    for s1 in rem:
                        for s2 in rem:
                            if s2 != s1:
                                for s3 in rem:
                                    if s3 != s1 and s3 != s2:
                                        cl.append([-ev(n, z, a), -ev(n, a, s1), -ev(n, s1, s2), -ev(n, s2, s3), -ev(n, s3, b), -ev(n, b, z)])
        if spec.kind == "light" and spec.use_t2m:
            o_verts = list(range(r0, n))
            for z, nz in ((0, n0), (1, n1)):
                for i in range(len(nz)):
                    for j in range(i + 1, len(nz)):
                        a, b = nz[i], nz[j]
                        rem = [s for s in s_verts if s != a and s != b]
                        for o1 in o_verts:
                            for o2 in o_verts:
                                if o2 != o1:
                                    for c in rem:
                                        cl.append([-ev(n, z, a), -ev(n, a, o1), -ev(n, o1, c), -ev(n, c, o2), -ev(n, o2, b), -ev(n, b, z)])

    for t in extra_cuts:
        v0, v1, v2, v3, v4, v5 = t
        if len({v0, v1, v2, v3, v4, v5}) == 6 and all(0 <= v < n for v in t):
            cl.append([-ev(n, v0, v1), -ev(n, v1, v2), -ev(n, v2, v3), -ev(n, v3, v4), -ev(n, v4, v5), -ev(n, v5, v0)])

    return cl, top - 1


def solve_reenc_unsat(tag: str, spec: LeafSpecD6, need_cake: int = 1200) -> Dict[str, object]:
    """Run fresh CEGAR in PySAT under suffix-SB2/Totalizer, then verify LRAT via CaDiCaL + cake_lpr_safe."""
    init_cl, nvars = reencode_cnf(spec, D=6, T=21)
    seen = set()
    extra_cuts: List[C6Tuple] = []
    with Solver(name="cadical195", bootstrap_with=init_cl) as s:
        while s.solve():
            m = s.get_model()
            assert m is not None
            adj, edges, clique = decode_graph_d6(spec.n, spec.r0, m)
            cycs = find_c6_mitm(spec.n, adj, limit=500)
            if not cycs:
                raise RuntimeError(f"REENC SAT_STOP on {tag}!")
            batch = select_batch(cycs, seen, 50)
            assert batch
            for cyc in batch:
                seen.add(cyc)
                extra_cuts.append(cyc)
                s.add_clause([
                    -ev(spec.n, cyc[i], cyc[(i + 1) % 6]) for i in range(6)
                ])
    full_cl, nvars = reencode_cnf(spec, D=6, T=21, extra_cuts=extra_cuts)
    cnf_p = os.path.join(REENC_DIR, f"{tag}.cnf")
    lrat_p = os.path.join(REENC_DIR, f"{tag}.lrat")
    try:
        write_dimacs_stream(cnf_p, nvars, full_cl)
        res = certify_cnf_file(
            cnf_p, lrat_p, REENC_DIR, f"re_{tag}", "Phase3", f"reenc:{tag}",
            need_lrat=600, need_cake=need_cake, keep_xz_path=None,
        )
        return {
            "tag": tag, "status": "VERIFIED UNSAT", "extra_cuts": len(extra_cuts),
            "nvars": nvars, "nclauses": len(full_cl),
            "cake_rss_mb": res["cake_rss_mb"], "lrat_mb": res["lrat_mb"],
        }
    finally:
        for p in (cnf_p, lrat_p):
            if os.path.exists(p):
                os.remove(p)


def run_reenc_sat_control(tag: str, spec: LeafSpecD6, T: int) -> Dict[str, object]:
    extra_cuts: List[C6Tuple] = []
    seen = set()
    cnf_p = os.path.join(REENC_DIR, f"{tag}.cnf")
    try:
        for rnd in range(1, 61):
            full_cl, nvars = reencode_cnf(spec, D=6, T=T, extra_cuts=extra_cuts)
            write_dimacs_stream(cnf_p, nvars, full_cl)
            cad = run_low_wait4(
                300, [CADICAL_BIN, cnf_p], REENC_DIR, f"re_{tag}_r{rnd}", "Phase3", f"reenc:{tag}:r{rnd}"
            )
            assert cad["rc"] == 10, f"Expected rc=10 on {tag} rnd={rnd}, got {cad['rc']}"
            model = parse_cadical_model(str(cad["stdout"]))
            adj, edges, clique = decode_graph_d6(spec.n, spec.r0, model)
            cycs = find_c6_mitm(spec.n, adj, limit=500)
            if not cycs:
                ok, errs, stats = verify_witness(
                    spec.n, spec.r0, 6, T, edges, clique,
                    check_hmin_nbhd=False, check_sb1=True, check_sb2=False,
                    check_min_deg=(spec.kind in ("light", "r12Light")),
                    expected_profile=(spec.k11, spec.k10, spec.k01) if spec.kind == "light" else None,
                )
                assert ok, f"REENC witness invalid on {tag}: {errs}"
                return {"tag": tag, "rc": 10, "rounds": rnd, "verified": True, "stats": stats}
            batch = select_batch(cycs, seen, 50)
            assert batch, f"Control {tag} hit cycle already in seen!"
            for cyc in batch:
                seen.add(cyc)
                extra_cuts.append(cyc)
        raise RuntimeError(f"REENC control {tag} did not reach C6-free witness in 60 rounds")
    finally:
        if os.path.exists(cnf_p):
            os.remove(cnf_p)


def save_reenc_cache(cache: dict) -> None:
    tmp = CACHE_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(cache, f, indent=2)
    os.replace(tmp, CACHE_PATH)


def main() -> None:
    os.makedirs(REENC_DIR, exist_ok=True)
    if os.path.exists(CACHE_PATH):
        with open(CACHE_PATH, "r", encoding="utf-8") as f:
            cache = json.load(f)
    else:
        cache = {}
    t0 = time.monotonic()

    # 1. 5 SAT controls
    ctrls = [
        ("ctrl_S11_k3", LeafSpecD6(12, 7, "light", 3, 1, 1, False), 15),
        ("ctrl_S11_k1", LeafSpecD6(12, 8, "light", 1, 4, 1, False), 15),
        ("ctrl_S11_k2", LeafSpecD6(12, 8, "light", 2, 2, 2, False), 15),
        ("ctrl_P1_k0", LeafSpecD6(15, 7, "light", 0, 5, 0, True), 20),
        ("ctrl_unsplit", LeafSpecD6(15, 7, "unsplit"), 20),
    ]
    for tag, spec, T in ctrls:
        if tag not in cache:
            cache[tag] = run_reenc_sat_control(tag, spec, T)
            save_reenc_cache(cache)
    print("[Phase3] 5/5 SAT controls VERIFIED OK", flush=True)

    # 2. 3 k10 < k01 mirror checks
    mirrors = [
        ("mirror_n12_r7_p1_0_4", LeafSpecD6(12, 7, "light", 1, 0, 4, False)),
        ("mirror_n14_r9_p0_3_4", LeafSpecD6(14, 9, "light", 0, 3, 4, True)),
        ("mirror_n13_r8_p2_1_3", LeafSpecD6(13, 8, "light", 2, 1, 3, False)),
    ]
    for tag, spec in mirrors:
        if tag not in cache:
            cache[tag] = solve_reenc_unsat(tag, spec, need_cake=800)
            save_reenc_cache(cache)
    print("[Phase3] 3/3 mirror checks VERIFIED UNSAT", flush=True)

    # 3. All 392 Stage 3b+ leaves
    specs = build_stage3b_specs()
    for idx, spec in enumerate(specs, 1):
        lid = spec.leaf_id
        if lid in cache:
            continue
        need_c = 400 if spec.r0 == 12 else (800 if spec.r0 in (6, 9, 10, 11) else 1200)
        cache[lid] = solve_reenc_unsat(lid, spec, need_cake=need_c)
        save_reenc_cache(cache)
        if idx <= 5 or idx % 40 == 0 or idx == 392:
            print(f"[Phase3 {idx}/392] {lid}: VERIFIED UNSAT cake_rss={cache[lid]['cake_rss_mb']}MB", flush=True)

    summary = {
        "sat_controls_ok": 5,
        "mirrors_unsat_ok": 3,
        "leaves_unsat_ok": sum(1 for s in specs if cache[s.leaf_id]["status"] == "VERIFIED UNSAT"),
        "max_cake_rss_mb": max(float(cache[s.leaf_id]["cake_rss_mb"]) for s in specs),
        "wall_s": round(time.monotonic() - t0, 2),
    }
    with open(os.path.join(REENC_DIR, "phase3_summary.json"), "w", encoding="utf-8") as sf:
        json.dump(summary, sf, indent=2)
    print(f"[Phase3] COMPLETE: {json.dumps(summary, indent=2)}", flush=True)


if __name__ == "__main__":
    main()
