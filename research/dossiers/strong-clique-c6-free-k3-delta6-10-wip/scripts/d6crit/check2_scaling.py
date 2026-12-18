import sys
sys.dont_write_bytecode = True
sys.path.insert(0, '/workspace/research/STRC6')
import cegar_d4 as cg
from pysat.solvers import Solver

# 1. Exact CNFC6_D5-style formula counts for D=5 and D=6
def light_base_counts(n, r0, D, T, k11, k10, k01, r2d_b1=False):
    cl, top_m1 = cg.cnf_gen(n, r0, D, T)
    top = top_m1 + 1
    # profileUnitClauses: 2 * (k11 + k10 + k01) = 2 * (r0 - 2)
    prof_cl = 2 * (r0 - 2)
    dmin = max(1, r0 - D)
    min_cl = 0
    for u in range(n):
        c, top = cg.at_least_seq(cg.deg_lits(n, r0, u), dmin, top)
        min_cl += len(c)
    b1_cl = 0
    if r2d_b1:
        for u, v in cg.cpairs(n, r0):
            for w in range(n):
                if w != u and w != v and not ((u < 2 and r0 <= w) or (v < 2 and r0 <= w)):
                    b1_cl += 1
    return top - 1, len(cl) + prof_cl + min_cl + b1_cl, len(cl)

def anchor_cut_counts(n, r0, k11, k10, k01, unsplit=False):
    S = r0 - 2
    O = n - r0
    SO = n - 2
    if unsplit:
        t1 = S * (S - 1) * (SO - 2) * (SO - 3) if SO >= 4 else 0
        t2a = 2 * (S * (S - 1) // 2) * O * (O - 1) * (O - 2) if O >= 3 else 0
        t2b = 0
        return t1, t2a, t2b
    n0 = k11 + k10
    n1 = k11 + k01
    # t1: a0 in n0, a1 in n1, a0 != a1 -> n0*n1 - k11 pairs
    pairs_01 = n0 * n1 - k11
    t1 = pairs_01 * (SO - 2) * (SO - 3) if SO >= 4 else 0
    # t2a: (orderedPairs n0 + orderedPairs n1) * O*(O-1)*(O-2)
    p2 = n0 * (n0 - 1) // 2 + n1 * (n1 - 1) // 2
    t2a = p2 * O * (O - 1) * (O - 2) if O >= 3 else 0
    # t2b: p2 * (S-2)*(S-3)*(S-4)
    t2b = p2 * (S - 2) * (S - 3) * (S - 4) if S >= 5 else 0
    # t2m (z - a - o1 - c - o2 - b - z): p2 * O*(O-1) * (S-2)
    t2m = p2 * O * (O - 1) * (S - 2) if (O >= 2 and S >= 3) else 0
    return t1, t2a, t2b, t2m

print("=== Exact CNFC6_D5-style sizes at D=6, T=21 (selected cells) ===")
tests = [
    (22, 6, 0, 2, 2, True, False),
    (26, 7, 0, 3, 2, True, False),
    (30, 8, 0, 5, 1, False, False),
    (19, 8, 0, 5, 1, False, False),
    (16, 8, 0, 5, 1, False, False),
    (31, 9, 0, 5, 2, False, False),
    (26, 9, 0, 5, 2, False, False),
    (18, 9, 0, 4, 3, False, False),
    (16, 9, 0, 4, 3, False, False),
    (32, 10, 0, 5, 3, False, False),
    (12, 10, 0, 5, 3, False, False),
    (33, 11, 0, 5, 4, False, False),
    (13, 11, 0, 5, 4, False, False),
    (34, 12, 0, 5, 5, False, True),
    (13, 12, 0, 5, 5, False, True),
]
for n, r0, k11, k10, k01, uns, r2d in tests:
    if uns:
        cl, nv = cg.cnf_gen(n, r0, 6, 21)
        t1, t2a, t2b = anchor_cut_counts(n, r0, k11, k10, k01, unsplit=True)
        print(f"({n:2d},{r0:2d}) unsplit: base={nv}/{len(cl)}, +T1={len(cl)+t1}, +T1+T2a={len(cl)+t1+t2a} (T1={t1}, T2a={t2a})")
    else:
        nv, cl_l, cl_b = light_base_counts(n, r0, 6, 21, k11, k10, k01, r2d_b1=r2d)
        t1, t2a, t2b, t2m = anchor_cut_counts(n, r0, k11, k10, k01, unsplit=False)
        print(f"({n:2d},{r0:2d})({k11},{k10},{k01}): base_only={cl_b}, light_nv={nv}, light_cl={cl_l}, +T1+T2b={cl_l+t1+t2b}, +T1+T2a+T2b={cl_l+t1+t2a+t2b} (T1={t1}, T2a={t2a}, T2b={t2b}, T2m={t2m})")

# 2. Check the (15, 9) D6 T20 SAT control AND (15, 7) D6 T20 AND (15, 6) D6 T20!
print("\n=== Checking Hairy K5 at D=6, T=20 ===")
# Build Hairy K5 at D=6: core {0..4}, leaves 5..14 (2 per core vertex)
adj = [set() for _ in range(15)]
for i in range(5):
    for j in range(i+1, 5):
        adj[i].add(j); adj[j].add(i)
for i in range(5):
    for k in range(2):
        lf = 5 + 2*i + k
        adj[i].add(lf); adj[lf].add(i)
r_core = len((adj[0] | {0}) | (adj[1] | {1}))
r_pend = len((adj[0] | {0}) | (adj[5] | {5}))
print(f"Hairy K5 (D=6): |N[u] u N[v]| for core edge = {r_core}, for pendant edge = {r_pend}, true min r0 = {min(r_core, r_pend)}")

# Test (15, 9) D=6 T=20 WITH min-degree d_min = 9 - 6 = 3 (like lightBaseCNF) vs WITHOUT!
for r0_test, add_mindeg in [(6, False), (7, False), (9, False), (9, True)]:
    base, nv = cg.cnf_gen(15, r0_test, 6, 20)
    top = nv + 1
    if add_mindeg:
        dmin = max(1, r0_test - 6)
        for u in range(15):
            c, top = cg.at_least_seq(cg.deg_lits(15, r0_test, u), dmin, top)
            base.extend(c)
    cuts = 0; it = 0; st = None; degs = None; min_nbhd = None
    with Solver(name="cadical195", bootstrap_with=base) as s:
        while it < 150:
            it += 1
            if not s.solve():
                st = "UNSAT"; break
            adj_m, edges, cl = cg.decode_graph(15, s.get_model())
            cy = cg.find_c6_cycles(adj_m, 15, limit=50)
            if not cy:
                st = "SAT"
                degs = sorted(len(a) for a in adj_m)
                min_nbhd = min(len(set(adj_m[u]) | set(adj_m[v]) | {u, v}) for u, v in cl)
                break
            for c in cy:
                s.add_clause(cg.c6_clause(15, c)); cuts += 1
        else:
            st = "ITER_CAP"
    print(f"Control (15, r0={r0_test}, D=6, T=20, minDeg={add_mindeg}): {st}, iters={it}, cuts={cuts}, degs={degs}, actual_min_r0={min_nbhd}")
