import sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, '/workspace/research/STRC6')
import cegar_d4 as cg
from pysat.solvers import Solver

def solve_fixed_W(D, T, u, w, W_edges, U_edges, i_sz, e_budget=None, time_cap=10.0):
    """
    Fixed-H[W] + Fixed-G[U] Tutte-Berge residual SAT solver:
    Vertices: U = 0..u-1, W = u..u+w-1, I0 = u+w..n-1.
    - H[W] is FIXED to W_edges (exact unit clauses for hvar in W x W)!
      (Note: G[W] may still have extra non-H edges inside W!)
    - G[U] is FIXED to U_edges (unit clauses for ev in U x U)!
    - H has NO edges in W x I0 or I0 x I0.
    - Every x in I0 has >= 1 H-edge to U.
    - If e_budget is set, sum_{x in U} (deg_G(x) - deg_H(x) + (D - deg_G(x))) <= e_budget,
      i.e., sum_{x in U} deg_H(x) >= u*D - e_budget - 2*m_ex? Wait: exact identity is
      |E(H)| = sum_{x in U} deg_H(x) - |E(H[U])| + |E(H[W])| >= T, which is ALREADY enforced by |E(H)| >= T!
    - Lex symmetry breaking on I0 over (H-edges to U, G-edges to U, G-edges to W).
    """
    t0 = time.time()
    n = u + w + i_sz
    def ev(a, b): return (a * n + b + 1) if a < b else (b * n + a + 1)
    hpairs = [(a, b) for a in range(n) for b in range(a + 1, n) if not (b >= u + w and a >= u)]
    hvar = {p: n * n + 1 + idx for idx, p in enumerate(hpairs)}
    top = n * n + 1 + len(hpairs)
    cl = []

    # Fix H[W]
    W_set = {(min(a, b) + u, max(a, b) + u) for a, b in W_edges}
    for a in range(u, u + w):
        for b in range(a + 1, u + w):
            if (a, b) in W_set:
                cl.append([hvar[(a, b)]])
                cl.append([ev(a, b)])
            else:
                cl.append([-hvar[(a, b)]])
    # Fix G[U]
    U_set = {(min(a, b), max(a, b)) for a, b in U_edges}
    for a in range(u):
        for b in range(a + 1, u):
            if (a, b) in U_set:
                cl.append([ev(a, b)])
            else:
                cl.append([-ev(a, b)])
                cl.append([-hvar[(a, b)]])
    # c -> e
    for p, cv in hvar.items():
        cl.append([-cv, ev(*p)])
    # active I0
    for x in range(u + w, n):
        cl.append([hvar[(a, x)] for a in range(u)])
    # pairwise strong adjacency on disjoint H-pairs
    for i1 in range(len(hpairs)):
        a, b = hpairs[i1]; cv1 = hvar[(a, b)]
        for i2 in range(i1 + 1, len(hpairs)):
            x, y = hpairs[i2]
            if a != x and a != y and b != x and b != y:
                cl.append([-cv1, -hvar[(x, y)], ev(a, x), ev(a, y), ev(b, x), ev(b, y)])
    # deg_G(v) <= D
    for v in range(n):
        lits = [ev(v, z) for z in range(n) if z != v]
        c, top = cg.at_most_seq(lits, D, top)
        cl.extend(c)
    # |E(H)| >= T (only count non-W H-edges >= T - |W_set|!)
    nonW_hpairs = [p for p in hpairs if not (u <= p[0] < u + w and u <= p[1] < u + w)]
    need_rem = T - len(W_set)
    c, top = cg.at_least_seq([hvar[p] for p in nonW_hpairs], need_rem, top)
    cl.extend(c)
    # lex symmetry breaking on I0
    for k in range(max(0, i_sz - 1)):
        x1, x2 = u + w + k, u + w + k + 1
        xs = [hvar[(a, x1)] for a in range(u)] + [ev(a, x1) for a in range(u + w)]
        ys = [hvar[(a, x2)] for a in range(u)] + [ev(a, x2) for a in range(u + w)]
        c, top = cg.lex_ge_enc(xs, ys, top)
        cl.extend(c)

    nvars = top - 1; nbase = len(cl)
    cuts = 0; it = 0
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        while (time.time() - t0) < time_cap:
            it += 1
            if not s.solve():
                return dict(status="UNSAT", n=n, vars=nvars, cl=nbase, it=it, cuts=cuts, s=round(time.time()-t0, 3))
            pos = {l for l in s.get_model() if l > 0}
            adjG = [[] for _ in range(n)]
            for a in range(n):
                for b in range(a + 1, n):
                    if ev(a, b) in pos: adjG[a].append(b); adjG[b].append(a)
            cy = cg.find_c6_cycles(adjG, n, limit=50)
            if not cy:
                return dict(status="SAT", n=n, vars=nvars, cl=nbase, it=it, cuts=cuts, s=round(time.time()-t0, 3))
            for cyc in cy:
                s.add_clause([-ev(cyc[k], cyc[(k+1)%6]) for k in range(6)]); cuts += 1
    return dict(status="TIMEOUT", n=n, vars=nvars, cl=nbase, it=it, cuts=cuts, s=round(time.time()-t0, 3))

# Test 1: D=7 T=26 |U|=2, W = K4.K4 (7 verts, 12 edges: K4 on 0..3 and K4 on 3..6), G[U] = empty, |I0| = 8 (n=17)
K4K4 = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
print("D=7 |U|=2 W=K4.K4   G[U]=0  |I0|=8  (n=17):", solve_fixed_W(7, 26, 2, 7, K4K4, [], 8))

# Test 2: D=7 T=26 |U|=3, W = K4+pendant (5 verts, 7 edges), G[U] = P3, |I0| = 12 (n=20)
K4p = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4)]
print("D=7 |U|=3 W=K4+pend G[U]=P3 |I0|=12 (n=20):", solve_fixed_W(7, 26, 3, 5, K4p, [(0,1),(1,2)], 12))
print("D=7 |U|=3 W=K4+pend G[U]=0  |I0|=12 (n=20):", solve_fixed_W(7, 26, 3, 5, K4p, [], 12))

# Test 3: D=7 T=26 |U|=3, W = K2 v bar(K3) (5 verts, 7 edges), G[U] = P3 and 0, |I0| = 12 (n=20)
K2K3b = [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]
print("D=7 |U|=3 W=K2v3K1  G[U]=P3 |I0|=12 (n=20):", solve_fixed_W(7, 26, 3, 5, K2K3b, [(0,1),(1,2)], 12))
print("D=7 |U|=3 W=K2v3K1  G[U]=0  |I0|=12 (n=20):", solve_fixed_W(7, 26, 3, 5, K2K3b, [], 12))

# Test 4: D=7 T=26 |U|=3, W = K3 u K3 (6 verts, 6 edges), G[U] = K2 u K1, |I0| = 12 (n=21)
twoK3 = [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)]
print("D=7 |U|=3 W=2K3     G[U]=K2 |I0|=12 (n=21):", solve_fixed_W(7, 26, 3, 6, twoK3, [(0,1)], 12))

# Test 5: D=6 T=21 |U|=4, W = K3 (3 verts, 3 edges), G[U] = K2 u 2K1, |I0| = 10 (n=17)
K3 = [(0,1),(0,2),(1,2)]
print("D=6 |U|=4 W=K3      G[U]=K2 |I0|=10 (n=17):", solve_fixed_W(6, 21, 4, 3, K3, [(0,1)], 10))
# Test 6: D=6 T=21 |U|=4, W = P3 (3 verts, 2 edges), G[U] = 2K2, |I0| = 12 (n=19)
P3 = [(0,1),(1,2)]
print("D=6 |U|=4 W=P3      G[U]=2K2|I0|=12 (n=19):", solve_fixed_W(6, 21, 4, 3, P3, [(0,1),(2,3)], 12))
