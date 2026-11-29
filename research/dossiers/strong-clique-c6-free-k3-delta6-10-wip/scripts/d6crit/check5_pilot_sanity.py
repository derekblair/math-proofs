import sys, time, itertools
sys.dont_write_bytecode = True
sys.path.insert(0, '/workspace/research/STRC6')
import cegar_d4 as cg
from pysat.solvers import Solver

def solve_tb_cell(D, T, u, w, i_sz, add_ext_r3=True, max_iters=200, time_cap=10.0):
    """
    Minimal Tutte-Berge-restricted CEGAR solver on V = U (0..u-1) u W (u..u+w-1) u I0 (u+w..n-1).
    Constraints:
    - H <= G, |E(H)| >= T, deg_G(v) <= D for all v
    - H has NO edges in I0 x I0 or W x I0
    - Every v in I0 has >= 1 H-edge to U (active vertex)
    - Pairwise strong adjacency in G for all disjoint pairs in H
    - Lex symmetry breaking on I0 (over H- and G-adjacencies to U)
    - CEGAR cuts: C6 in G + (optionally) forbidden 5-vertex subgraphs in H (ExtR3)
    """
    t0 = time.time()
    n = u + w + i_sz
    def ev(a, b): return (a * n + b + 1) if a < b else (b * n + a + 1)
    hpairs = []
    for a in range(n):
        for b in range(a + 1, n):
            if b >= u + w and a >= u:
                continue
            hpairs.append((a, b))
    hvar = {p: n * n + 1 + idx for idx, p in enumerate(hpairs)}
    top = n * n + 1 + len(hpairs)
    cl = []
    # c -> e
    for p, cv in hvar.items():
        cl.append([-cv, ev(*p)])
    # active I0: each x in I0 has >= 1 H-edge to U
    for x in range(u + w, n):
        if u > 0:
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
    # |E(H)| >= T
    c, top = cg.at_least_seq([hvar[p] for p in hpairs], T, top)
    cl.extend(c)
    # lex symmetry breaking on I0 columns (H-edges to U, then G-edges to U)
    for k in range(max(0, i_sz - 1)):
        x1, x2 = u + w + k, u + w + k + 1
        xs = [hvar[(a, x1)] for a in range(u)] + [ev(a, x1) for a in range(u)]
        ys = [hvar[(a, x2)] for a in range(u)] + [ev(a, x2) for a in range(u)]
        c, top = cg.lex_ge_enc(xs, ys, top)
        cl.extend(c)

    nvars = top - 1
    nbase = len(cl)
    cuts_c6 = 0; cuts_r3 = 0; it = 0
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        while it < max_iters and (time.time() - t0) < time_cap:
            it += 1
            if not s.solve():
                return dict(status="UNSAT", n=n, vars=nvars, cl=nbase, it=it, c6=cuts_c6, r3=cuts_r3, s=round(time.time()-t0, 2))
            pos = {l for l in s.get_model() if l > 0}
            adjG = [set() for _ in range(n)]
            for a in range(n):
                for b in range(a + 1, n):
                    if ev(a, b) in pos: adjG[a].add(b); adjG[b].add(a)
            adjH = [set() for _ in range(n)]
            for (a, b), cv in hvar.items():
                if cv in pos: adjH[a].add(b); adjH[b].add(a)
            cy = cg.find_c6_cycles([sorted(a) for a in adjG], n, limit=50)
            b5 = []
            if add_ext_r3 and (u + w) >= 5:
                # Check 5-subsets in U u W (actually any 5-subset in H; check U u W first + any H-vertices)
                verts = [v for v in range(n) if len(adjH[v]) >= 2]
                if len(verts) <= 14:
                    for sub in itertools.combinations(verts, 5):
                        es = [(a, b) for a, b in itertools.combinations(sub, 2) if b in adjH[a]]
                        m = len(es)
                        if m >= 8:
                            b5.append(es[:8])
                        elif m == 7:
                            degs = sorted(sum(1 for z in sub if z in adjH[a]) for a in sub)
                            if degs not in ([2,2,2,4,4], [1,3,3,3,4]):
                                b5.append(es)
                        if len(b5) >= 30: break
            if not cy and not b5:
                return dict(status="SAT", n=n, vars=nvars, cl=nbase, it=it, c6=cuts_c6, r3=cuts_r3, s=round(time.time()-t0, 2))
            for cyc in cy:
                s.add_clause([-ev(cyc[k], cyc[(k+1)%6]) for k in range(6)]); cuts_c6 += 1
            for bes in b5:
                s.add_clause([-hvar[(min(a,b), max(a,b))] for a, b in bes]); cuts_r3 += 1
    return dict(status="CAP", n=n, vars=nvars, cl=nbase, it=it, c6=cuts_c6, r3=cuts_r3, s=round(time.time()-t0, 2))

print("=== Tiny Tutte-Berge-restricted SAT sanity checks ===")
# 1. Control: Hairy K5 at D=6, T=20 lives at |U|=5, W=0, I0=10 (disable ExtR3 since Hairy K5 contains K5!)
print("Control D=6 T=20 |U|=5 W=0 I0=10 (no ExtR3):", solve_tb_cell(6, 20, 5, 0, 10, add_ext_r3=False))
# 2. Control: G3^(2) at D=6, T=19 lives at |U|=4, W=0, I0=9 (should be SAT with ExtR3=True!)
print("Control D=6 T=19 |U|=4 W=0 I0=9  (ExtR3=True):", solve_tb_cell(6, 19, 4, 0, 9, add_ext_r3=True))
# 3. Real D=7 T=26 |U|=0 W=11 I0=0 (with ExtR3)
print("Real    D=7 T=26 |U|=0 W=11 I0=0 (ExtR3=True):", solve_tb_cell(7, 26, 0, 11, 0, add_ext_r3=True))
# 4. Real D=7 T=26 |U|=2 W=7 I0=8 (with ExtR3)
print("Real    D=7 T=26 |U|=2 W=7  I0=8 (ExtR3=True):", solve_tb_cell(7, 26, 2, 7, 8, add_ext_r3=True))
# 5. Real D=6 T=21 |U|=0 W=11 I0=0 (with ExtR3)
print("Real    D=6 T=21 |U|=0 W=11 I0=0 (ExtR3=True):", solve_tb_cell(6, 21, 0, 11, 0, add_ext_r3=True))
