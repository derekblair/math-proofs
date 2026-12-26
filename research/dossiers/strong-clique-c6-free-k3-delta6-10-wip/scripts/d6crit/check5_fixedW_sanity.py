import sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, '/workspace/research/STRC6')
import cegar_d4 as cg
from pysat.solvers import Solver

def solve_fixed_W_le(D, T, u, w, W_edges, U_edges, max_i_sz, time_cap=10.0):
    """
    Sound <= max_i_sz version: does NOT require every x in I0 to be active!
    Instead, I0 vertices are optional (isolated vertices in I0 simply have 0 edges),
    with lex symmetry breaking pushing all active I0 vertices to the front!
    This covers ALL 0 <= |I0| <= max_i_sz in ONE single SAT call!
    """
    t0 = time.time()
    n = u + w + max_i_sz
    def ev(a, b): return (a * n + b + 1) if a < b else (b * n + a + 1)
    hpairs = [(a, b) for a in range(n) for b in range(a + 1, n) if not (b >= u + w and a >= u)]
    hvar = {p: n * n + 1 + idx for idx, p in enumerate(hpairs)}
    top = n * n + 1 + len(hpairs)
    cl = []

    W_set = {(min(a, b) + u, max(a, b) + u) for a, b in W_edges}
    for a in range(u, u + w):
        for b in range(a + 1, u + w):
            if (a, b) in W_set:
                cl.append([hvar[(a, b)]]); cl.append([ev(a, b)])
            else:
                cl.append([-hvar[(a, b)]])
    U_set = {(min(a, b), max(a, b)) for a, b in U_edges}
    for a in range(u):
        for b in range(a + 1, u):
            if (a, b) in U_set:
                cl.append([ev(a, b)])
            else:
                cl.append([-ev(a, b)]); cl.append([-hvar[(a, b)]])
    for p, cv in hvar.items():
        cl.append([-cv, ev(*p)])
    # NO forced active clause on I0 -> covers ALL 0 <= |I0| <= max_i_sz at once!
    for i1 in range(len(hpairs)):
        a, b = hpairs[i1]; cv1 = hvar[(a, b)]
        for i2 in range(i1 + 1, len(hpairs)):
            x, y = hpairs[i2]
            if a != x and a != y and b != x and b != y:
                cl.append([-cv1, -hvar[(x, y)], ev(a, x), ev(a, y), ev(b, x), ev(b, y)])
    for v in range(n):
        lits = [ev(v, z) for z in range(n) if z != v]
        c, top = cg.at_most_seq(lits, D, top)
        cl.extend(c)
    nonW_hpairs = [p for p in hpairs if not (u <= p[0] < u + w and u <= p[1] < u + w)]
    need_rem = T - len(W_set)
    c, top = cg.at_least_seq([hvar[p] for p in nonW_hpairs], need_rem, top)
    cl.extend(c)
    for k in range(max(0, max_i_sz - 1)):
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

# SAT CONTROL 1: G3^(2) at D=6, T=19: |U|=4, W=0, G[U]=K4-e (5 edges), |I0|=10 (<=12)
K4me = [(0,1),(0,2),(0,3),(1,2),(1,3)]  # missing (2,3)
print("CTRL D=6 T=19 |U|=4 W=0 G[U]=K4-e |I0|<=12:", solve_fixed_W_le(6, 19, 4, 0, [], K4me, 12))

# SAT CONTROL 2: Hairy K5 at D=6, T=20: |U|=5, W=0, G[U]=K5, |I0|<=10
K5 = [(i,j) for i in range(5) for j in range(i+1,5)]
print("CTRL D=6 T=20 |U|=5 W=0 G[U]=K5   |I0|<=10:", solve_fixed_W_le(6, 20, 5, 0, [], K5, 10))

# REAL ALL-|I0|<=max CHECKS:
K4K4 = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
print("REAL D=7 T=26 |U|=2 W=K4.K4   G[U]=0  |I0|<=8 :", solve_fixed_W_le(7, 26, 2, 7, K4K4, [], 8))
K4p = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4)]
print("REAL D=7 T=26 |U|=3 W=K4+pend G[U]=P3 |I0|<=12:", solve_fixed_W_le(7, 26, 3, 5, K4p, [(0,1),(1,2)], 12))
print("REAL D=7 T=26 |U|=3 W=K4+pend G[U]=0  |I0|<=12:", solve_fixed_W_le(7, 26, 3, 5, K4p, [], 12))
K2K3b = [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]
print("REAL D=7 T=26 |U|=3 W=K2v3K1  G[U]=P3 |I0|<=12:", solve_fixed_W_le(7, 26, 3, 5, K2K3b, [(0,1),(1,2)], 12))
twoK3 = [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)]
print("REAL D=7 T=26 |U|=3 W=2K3     G[U]=K2 |I0|<=12:", solve_fixed_W_le(7, 26, 3, 6, twoK3, [(0,1)], 12))
K3 = [(0,1),(0,2),(1,2)]
print("REAL D=6 T=21 |U|=4 W=K3      G[U]=K2 |I0|<=10:", solve_fixed_W_le(6, 21, 4, 3, K3, [(0,1)], 10))
P3 = [(0,1),(1,2)]
print("REAL D=6 T=21 |U|=4 W=P3      G[U]=2K2|I0|<=12:", solve_fixed_W_le(6, 21, 4, 3, P3, [(0,1),(2,3)], 12))
