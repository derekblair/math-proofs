#!/usr/bin/env python3
"""
Exact Lean-matching CNF generator (matching STRC6/l149/CNF.lean cnfGen),
incremental CEGAR C6 cut solver, drat-trim proof-core pruner, and Lean CutsD4 emitter.
"""
import os
import sys
import json
import time
import subprocess
from pysat.solvers import Solver

CADICAL_BIN = "/workspace/tools/sms/cadical_sms/build/cadical"
DRAT_TRIM = "/workspace/tools/drat-trim/drat-trim"
CAKE_LPR = "/workspace/tools/cake_lpr/cake_lpr_safe"

def e_var(n: int, u: int, v: int) -> int:
    return (u * n + v + 1) if u < v else (v * n + u + 1)

def c_var(n: int, u: int, v: int) -> int:
    return n * n + e_var(n, u, v)

def base_top(n: int) -> int:
    return 2 * n * n + 1

def cpairs(n: int, r0: int):
    return [(u, v) for u in range(r0) for v in range(u + 1, n)]

def ordered_pairs(xs):
    res = []
    m = len(xs)
    for i in range(m):
        for j in range(i + 1, m):
            res.append((xs[i], xs[j]))
    return res

def core_clauses(n: int, r0: int):
    cp = cpairs(n, r0)
    cl = [[e_var(n, 0, 1)], [c_var(n, 0, 1)]]
    for s in range(2, r0):
        cl.append([e_var(n, 0, s), e_var(n, 1, s)])
    for o in range(r0, n):
        cl.append([-e_var(n, 0, o)])
        cl.append([-e_var(n, 1, o)])
    for u, v in cp:
        cl.append([-c_var(n, u, v), e_var(n, u, v)])
    for o in range(r0, n):
        cl.append([c_var(n, s, o) for s in range(2, r0)])
    for s in range(2, r0):
        cl.append([c_var(n, s, w) for w in range(n) if w != s])
    for (a, b), (x, y) in ordered_pairs(cp):
        if a != x and a != y and b != x and b != y:
            cl.append([
                -c_var(n, a, b), -c_var(n, x, y),
                e_var(n, a, x), e_var(n, a, y), e_var(n, b, x), e_var(n, b, y)
            ])
    for s in range(r0 - 3):
        cl.append([e_var(n, 0, 2 + s), -e_var(n, 0, 3 + s)])
        cl.append([-e_var(n, 0, 2 + s), -e_var(n, 0, 3 + s),
                   e_var(n, 1, 2 + s), -e_var(n, 1, 3 + s)])
    return cl

def at_most_seq(lits, k: int, base: int):
    m = len(lits)
    if m <= k:
        return [], base
    if k == 0:
        return [[-l] for l in lits], base
    def s(i, j):
        return base + i * k + j
    cl = []
    for i, l in enumerate(lits):
        if i + 1 < m:
            cl.append([-l, s(i, 0)])
        if 0 < i and i + 1 < m:
            for j in range(k):
                cl.append([-s(i - 1, j), s(i, j)])
            for j in range(k - 1):
                cl.append([-l, -s(i - 1, j), s(i, j + 1)])
        if 0 < i:
            cl.append([-l, -s(i - 1, k - 1)])
    return cl, base + (m - 1) * k

def at_least_seq(lits, k: int, base: int):
    m = len(lits)
    if k == 0:
        return [], base
    if m < k:
        return [[]], base
    def s(i, j):
        return base + i * k + j
    cl = []
    for i, l in enumerate(lits):
        if i == 0:
            cl.append([-s(0, 0), l])
            for j in range(k - 1):
                cl.append([-s(0, j + 1)])
        else:
            cl.append([-s(i, 0), s(i - 1, 0), l])
            for j in range(k - 1):
                cl.append([-s(i, j + 1), s(i - 1, j)])
                cl.append([-s(i, j + 1), s(i - 1, j + 1), l])
    cl.append([s(m - 1, k - 1)])
    return cl, base + m * k

def lex_ge_enc(xs, ys, base: int):
    m = len(xs)
    if m == 0:
        return [], base
    def q(k):
        return base + k
    cl = []
    for k, (x, y) in enumerate(zip(xs, ys)):
        if k == 0:
            cl.append([x, -y])
        else:
            cl.append([-q(k - 1), x, -y])
        if k + 1 < m:
            if k == 0:
                cl.append([q(0), -x, -y])
                cl.append([q(0), x, y])
            else:
                cl.append([q(k), -q(k - 1), -x, -y])
                cl.append([q(k), -q(k - 1), x, y])
    return cl, base + (m - 1)

def deg_lits(n: int, r0: int, u: int):
    return [
        e_var(n, u, v)
        for v in range(n)
        if v != u and not ((u < 2 and r0 <= v) or (v < 2 and r0 <= u))
    ]

def cnf_gen(n: int, r0: int, D: int, T: int):
    cl = core_clauses(n, r0)
    top = base_top(n)
    for u in range(n):
        c, top = at_most_seq(deg_lits(n, r0, u), D, top)
        cl.extend(c)
    c, top = at_least_seq([c_var(n, u, v) for u, v in cpairs(n, r0)], T, top)
    cl.extend(c)
    for o in range(max(0, n - r0 - 1)):
        xs = [e_var(n, 2 + s, r0 + o) for s in range(r0 - 2)]
        ys = [e_var(n, 2 + s, r0 + o + 1) for s in range(r0 - 2)]
        c, top = lex_ge_enc(xs, ys, top)
        cl.extend(c)
    return cl, top - 1

def c6_clause(n: int, cyc):
    v0, v1, v2, v3, v4, v5 = cyc
    return [
        -e_var(n, v0, v1), -e_var(n, v1, v2), -e_var(n, v2, v3),
        -e_var(n, v3, v4), -e_var(n, v4, v5), -e_var(n, v5, v0),
    ]

def canonicalize_c6(path):
    idx = path.index(min(path))
    p = path[idx:] + path[:idx]
    if p[1] > p[5]:
        p = [p[0], p[5], p[4], p[3], p[2], p[1]]
    return tuple(p)

def find_c6_cycles(adj_list, n: int, limit: int = 50):
    found = set()
    for v0 in range(n):
        nbr0 = adj_list[v0]
        for v1 in nbr0:
            if v1 <= v0:
                continue
            for v2 in adj_list[v1]:
                if v2 <= v0 or v2 == v1:
                    continue
                for v3 in adj_list[v2]:
                    if v3 <= v0 or v3 == v1 or v3 == v2:
                        continue
                    for v4 in adj_list[v3]:
                        if v4 <= v0 or v4 == v1 or v4 == v2 or v4 == v3:
                            continue
                        for v5 in adj_list[v4]:
                            if v5 <= v1 or v5 == v2 or v5 == v3 or v5 == v4:
                                continue
                            if v0 in adj_list[v5]:
                                found.add((v0, v1, v2, v3, v4, v5))
                                if len(found) >= limit:
                                    return sorted(found)
    return sorted(found)

def decode_graph(n: int, model):
    pos = {l for l in model if l > 0}
    adj = [set() for _ in range(n)]
    edges = []
    clique = []
    for u in range(n):
        for v in range(u + 1, n):
            if e_var(n, u, v) in pos:
                adj[u].add(v)
                adj[v].add(u)
                edges.append((u, v))
            if c_var(n, u, v) in pos:
                clique.append((u, v))
    return [sorted(s) for s in adj], edges, clique

def write_dimacs(path: str, nvars: int, clauses):
    with open(path, "w") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")

def solve_case_cegar(n: int, r0: int, D: int, T: int, workdir: str, batch_limit: int = 50):
    t0 = time.time()
    base_cl, nvars = cnf_gen(n, r0, D, T)
    cuts = []
    cut_set = set()
    iters = 0
    with Solver(name="cadical195", bootstrap_with=base_cl) as s:
        while True:
            iters += 1
            sat = s.solve()
            if not sat:
                break
            model = s.get_model()
            adj, edges, clique = decode_graph(n, model)
            cycs = find_c6_cycles(adj, n, limit=batch_limit)
            if not cycs:
                # Genuine C6-free witness!
                return {
                    "status": "SAT",
                    "n": n, "r0": r0, "D": D, "T": T,
                    "edges": edges, "clique": clique,
                    "iters": iters, "cuts": len(cuts),
                    "time_s": round(time.time() - t0, 3),
                }
            for cyc in cycs:
                if cyc not in cut_set:
                    cut_set.add(cyc)
                    cuts.append(cyc)
                    s.add_clause(c6_clause(n, cyc))

    # Core prune using cadical + drat-trim -c CORE
    all_cl = base_cl + [c6_clause(n, cyc) for cyc in cuts]
    clause_map = {}
    for cyc in cuts:
        clause_map[tuple(sorted(c6_clause(n, cyc)))] = cyc

    cnf_p = os.path.join(workdir, f"_tmp_n{n}_r{r0}.cnf")
    drat_p = os.path.join(workdir, f"_tmp_n{n}_r{r0}.drat")
    core_p = os.path.join(workdir, f"_tmp_n{n}_r{r0}.core")
    write_dimacs(cnf_p, nvars, all_cl)
    subprocess.run([CADICAL_BIN, "-q", "--binary=true", cnf_p, drat_p], check=False)
    dt_res = subprocess.run(
        [DRAT_TRIM, cnf_p, drat_p, "-c", core_p],
        capture_output=True, text=True, check=False
    )
    if "s VERIFIED" not in dt_res.stdout:
        raise RuntimeError(f"drat-trim failed on n={n}, r0={r0}: {dt_res.stdout}\n{dt_res.stderr}")

    pruned_cuts = []
    seen = set()
    with open(core_p) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("p ") or line.startswith("c "):
                continue
            lits = [int(x) for x in line.split() if x != "0"]
            key = tuple(sorted(lits))
            if key in clause_map and clause_map[key] not in seen:
                seen.add(clause_map[key])
                pruned_cuts.append(clause_map[key])
    for p in (cnf_p, drat_p, core_p):
        if os.path.exists(p):
            os.remove(p)

    return {
        "status": "UNSAT",
        "n": n, "r0": r0, "D": D, "T": T,
        "iters": iters,
        "cuts_raw": len(cuts),
        "cuts_core": len(pruned_cuts),
        "core_cuts": pruned_cuts,
        "nvars": nvars,
        "nbase_clauses": len(base_cl),
        "time_s": round(time.time() - t0, 3),
    }

def main():
    from audit_cases import audit
    outdir = "/workspace/research/STRC6/d4"
    os.makedirs(outdir, exist_ok=True)

    # First check D4T11 non-vacuity on (n=8, r0=5) — note H3 has n=8, Δ=4, |C|=11, C6-free, min anchor r0=5!
    sat_res = solve_case_cegar(8, 5, 4, 11, outdir)
    print("D4T11 sanity (n=8, r0=5):", sat_res["status"],
          f"edges={len(sat_res.get('edges', []))} clique={len(sat_res.get('clique', []))}", flush=True)
    assert sat_res["status"] == "SAT", "D4T11 unexpectedly UNSAT!"
    with open(os.path.join(outdir, "d4t11_witness.json"), "w") as f:
        json.dump(sat_res, f, indent=2)

    cases = audit(4, 12)
    summary = []
    total_raw = 0
    total_core = 0
    for n, r0 in cases:
        res = solve_case_cegar(n, r0, 4, 12, outdir)
        assert res["status"] == "UNSAT", f"UNEXPECTED SAT on D4T12 (n={n}, r0={r0})!"
        total_raw += res["cuts_raw"]
        total_core += res["cuts_core"]
        print(f"  case (n={n:2d}, r0={r0}): UNSAT in {res['iters']:3d} iters, "
              f"cuts raw={res['cuts_raw']:4d} -> core={res['cuts_core']:4d}, "
              f"time={res['time_s']}s", flush=True)
        summary.append(res)

    print(f"\nALL {len(cases)}/34 CASES UNSAT! Total cuts raw={total_raw} -> core={total_core}", flush=True)
    with open(os.path.join(outdir, "d4_cuts.json"), "w") as f:
        json.dump(summary, f, indent=2)

if __name__ == "__main__":
    main()
