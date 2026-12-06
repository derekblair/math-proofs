import sys, itertools
sys.dont_write_bytecode = True
sys.path.insert(0, '/workspace/research/STRC6')
import cegar_d4 as cg
from pysat.solvers import Solver

# 1. Check ex(7, {C6, ExtR3}) at m=13 (n=7, D<=7)
def find_bad5(adj_set, n, limit=50):
    bad = []
    for sub in itertools.combinations(range(n), 5):
        es = [(u, v) for u, v in itertools.combinations(sub, 2) if v in adj_set[u]]
        m = len(es)
        if m >= 8:
            bad.append(es[:8])
        elif m == 7:
            degs = sorted(sum(1 for w in sub if w in adj_set[u]) for u in sub)
            if degs not in ([2, 2, 2, 4, 4], [1, 3, 3, 3, 4]):
                bad.append(es)
        if len(bad) >= limit: break
    return bad

def test_n7_m13():
    n = 7; m_target = 13
    def ev(u, v): return (u * n + v + 1) if u < v else (v * n + u + 1)
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
    cl = []; top = n * n + 1
    c, top = cg.at_least_seq([ev(u, v) for u, v in edges], m_target, top)
    cl.extend(c)
    cuts = 0; it = 0
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        while True:
            it += 1
            if not s.solve():
                print(f"n=7 m=13 (C6 + ExtR3 free): UNSAT in {it} iters, {cuts} cuts!")
                return
            pos = {l for l in s.get_model() if l > 0}
            adj = [set() for _ in range(n)]
            es = []
            for u, v in edges:
                if ev(u, v) in pos: adj[u].add(v); adj[v].add(u); es.append((u, v))
            cy = cg.find_c6_cycles([sorted(a) for a in adj], n, limit=50)
            b5 = find_bad5(adj, n, limit=50)
            if not cy and not b5:
                print(f"n=7 m=13 (C6 + ExtR3 free): SAT! es={es}")
                return
            for cyc in cy: s.add_clause([-ev(cyc[k], cyc[(k+1)%6]) for k in range(6)]); cuts += 1
            for bes in b5: s.add_clause([-ev(u, v) for u, v in bes]); cuts += 1

test_n7_m13()

# 2. Check exact CNF sizes for Tutte-Berge-restricted SAT encoding:
#    Given (D, T, u, w_size, i_size):
#    Vertices: U = 0..u-1, W = u..u+w-1, I0 = u+w..n-1 (n = u + w + i).
#    G-edges: all C(n, 2) pairs -> e_var.
#    H-edges (clique edges): ONLY pairs in (U x U) u (U x W) u (W x W) u (U x I0)!
#    NO H-edges inside I0, NO H-edges between W and I0!
#    Strong-clique clauses: for disjoint pairs e1, e2 in H-pairs!
#    Degree <= D on all n vertices (actually only needed on all n vertices for G).
#    At least T H-edges!
#    Every vertex in I0 has >= 1 H-edge to U (active vertex)!
#    Symmetry breaking: lex order on I0 columns into U (and W)!
def tb_cnf_size(D, T, u, w, i_sz):
    n = u + w + i_sz
    def ev(a, b): return (a * n + b + 1) if a < b else (b * n + a + 1)
    # H-pairs: not both in I0, and not one in W and one in I0
    hpairs = []
    for a in range(n):
        for b in range(a + 1, n):
            in_U = (a < u)
            in_W = (u <= a < u + w)
            b_in_I = (b >= u + w)
            if b_in_I and not in_U:
                continue  # W-I0 or I0-I0 -> cannot be in H!
            hpairs.append((a, b))
    h_idx = {p: n * n + 1 + idx for idx, p in enumerate(hpairs)}
    top = n * n + 1 + len(hpairs)
    cl_cnt = 0
    # c -> e
    cl_cnt += len(hpairs)
    # active I0: each x in I0 has >= 1 H-edge to U
    cl_cnt += i_sz
    # pairwise strong adjacency on disjoint hpairs
    for idx1 in range(len(hpairs)):
        a, b = hpairs[idx1]
        for idx2 in range(idx1 + 1, len(hpairs)):
            x, y = hpairs[idx2]
            if a != x and a != y and b != x and b != y:
                cl_cnt += 1
    # deg_G(v) <= D for all v
    for v in range(n):
        m = n - 1
        if m > D:
            # at_most_seq: vars = (m-1)*D, clauses = (m-1) + (m-2)*(2*D-1) + (m-1)
            top += (m - 1) * D
            cl_cnt += (m - 1) + max(0, m - 2) * (2 * D - 1) + (m - 1)
    # at_least_seq(hpairs, T)
    m = len(hpairs)
    if m >= T:
        top += m * T
        cl_cnt += T + (m - 1) * (1 + 2 * (T - 1)) + 1
    # lex on I0 (over U-adjacencies of G + H, length 2*u)
    if i_sz >= 2:
        L = 2 * u
        top += (i_sz - 1) * max(0, L - 1)
        cl_cnt += (i_sz - 1) * (L + 2 * max(0, L - 1))
    return n, len(hpairs), top - 1, cl_cnt

print("\n=== Tutte-Berge-Restricted SAT CNF Sizes (vs ReducedWitness base CNF) ===")
for label, D, T, u, w, i_sz in [
    ("D=7 |U|=0 (single comp n=11)", 7, 26, 0, 11, 0),
    ("D=7 |U|=1 (C0=9, |I0|=7)",     7, 26, 1, 9,  7),
    ("D=7 |U|=2 (C0=7, |I0|=8)",     7, 26, 2, 7,  8),
    ("D=7 |U|=3 (W=5,  |I0|=12)",    7, 26, 3, 5, 12),
    ("D=7 |U|=3 (W=6,  |I0|=10)",    7, 26, 3, 6, 10),
    ("D=6 |U|=4 (C0=K3,|I0|=10)",    6, 21, 4, 3, 10),
    ("D=6 |U|=4 (C0=P3,|I0|=12)",    6, 21, 4, 3, 12),
    ("D=6 |U|=4 (C0=K2,|I0|=12)",    6, 21, 4, 2, 12),
    ("D=6 |U|=3 (W=5,  |I0|=10)",    6, 21, 3, 5, 10),
    ("D=6 |U|=2 (W=7,  |I0|=8)",     6, 21, 2, 7,  8),
    ("D=6 |U|=1 (W=9,  |I0|=6)",     6, 21, 1, 9,  6),
    ("D=6 |U|=0 (W=11, |I0|=0)",     6, 21, 0, 11, 0),
]:
    n, nh, nv, nc = tb_cnf_size(D, T, u, w, i_sz)
    print(f"  {label:30s}: n={n:2d}, |H-pairs|={nh:2d}, vars={nv:5d}, clauses={nc:6d}")
