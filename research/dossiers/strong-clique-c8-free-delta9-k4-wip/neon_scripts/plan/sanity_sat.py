# Neon brainstorm/plan, not a proof; native review pending
"""Section (0) small MaxSAT / CEGAR-SAT with symmetry breaking at Delta=9."""

import itertools
import time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF

D = 9

def find_all_c8s_limit(adj, limit=25):
    N = len(adj)
    found = []
    for u in range(N):
        nbrs = [w for w in adj[u] if w > u]
        if len(nbrs) < 2: continue
        nbr_set = set(nbrs)
        for w1 in nbrs:
            stack = [(w1, (1 << u) | (1 << w1), [u, w1])]
            while stack:
                x, mask, path = stack.pop()
                if len(path) == 7:
                    for y in adj[x]:
                        if y in nbr_set and y > w1 and not ((mask >> y) & 1):
                            found.append(path + [y])
                            if len(found) >= limit:
                                return found
                    continue
                for y in adj[x]:
                    if y > u and not ((mask >> y) & 1):
                        stack.append((y, mask | (1 << y), path + [y]))
    return found

# 1. Exact CEGAR-MaxSAT on N = 9 vertices (C8-free, Delta <= 9, max strong clique |C|)
def maxsat_small_N(N, max_rounds=80):
    t0 = time.time()
    vid = 1
    xvar = {}; cvar = {}
    for u in range(N):
        for v in range(u + 1, N):
            xvar[(u, v)] = vid; vid += 1
            cvar[(u, v)] = vid; vid += 1
    top = vid - 1
    hard = []
    for e in xvar:
        hard.append([-cvar[e], xvar[e]])
    # degree <= D
    for u in range(N):
        lits = [xvar[(min(u,v), max(u,v))] for v in range(N) if v != u]
        if D < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=D, top_id=top, encoding=EncType.seqcounter)
            hard.extend(cnf.clauses); top = cnf.nv
    # strong clique
    pairs = list(xvar.keys())
    for i in range(len(pairs)):
        a, b = pairs[i]
        for j in range(i + 1, len(pairs)):
            c, d = pairs[j]
            if len({a,b,c,d}) == 4:
                joins = [xvar[(min(p,q), max(p,q))] for p in (a,b) for q in (c,d)]
                hard.append([-cvar[(a,b)], -cvar[(c,d)]] + joins)
    # Break vertex symmetry: deg(0) >= deg(1) ... skip, just fix edge (0,1) in C
    hard.append([cvar[(0, 1)]])
    wcnf = WCNF()
    for cl in hard: wcnf.append(cl)
    for e in cvar: wcnf.append([cvar[e]], weight=1)
    with RC2(wcnf) as rc2:
        for rd in range(max_rounds):
            model = rc2.compute()
            if model is None:
                print(f"MaxSAT N={N}: UNSAT")
                return
            pos = {l for l in model if l > 0}
            adj = [set() for _ in range(N)]
            for (u, v), var in xvar.items():
                if var in pos: adj[u].add(v); adj[v].add(u)
            cycs = find_all_c8s_limit(adj, limit=20)
            if not cycs:
                csize = sum(1 for v in cvar.values() if v in pos)
                esize = sum(1 for v in xvar.values() if v in pos)
                print(f"Exact CEGAR-MaxSAT N={N} (D<=9): max |C| = {csize} (|E|={esize}) in {rd} C8-rounds ({time.time()-t0:.2f}s)")
                return csize
            for cyc in cycs:
                cl = []
                for i in range(8):
                    a, b = cyc[i], cyc[(i + 1) % 8]
                    if a > b: a, b = b, a
                    cl.append(-xvar[(a, b)])
                rc2.add_clause(cl)
    print(f"MaxSAT N={N}: hit max_rounds")

maxsat_small_N(8)
maxsat_small_N(9)

# 2. Exact CEGAR-SAT for (7,0) barrier with Wsz = 7..9 and multi-C8 + sharp-lemma implied clauses
# Wait: for (7,0) with G[U] fixed, check if target=43 is SAT on Wsz = 7, 8, 9, 10 with multi-C8 cuts (50/iter) + lex order on W
def cegar_70_sym(name, GU_edges, Wsz, target=43, max_iters=200):
    t0 = time.time()
    GU = {tuple(sorted(e)) for e in GU_edges}
    degU = [sum(1 for e in GU if u in e) for u in range(7)]
    vid = 1
    xvar = {}; cvar = {}
    for u in range(7):
        for w in range(Wsz):
            xvar[(u, w)] = vid; vid += 1
            cvar[(u, w)] = vid; vid += 1
    yvar = {}
    for w1 in range(Wsz):
        for w2 in range(w1 + 1, Wsz):
            yvar[(w1, w2)] = vid; vid += 1
    cin = {}
    for e in sorted(GU):
        cin[e] = vid; vid += 1
    top = vid - 1

    clauses = []
    for k in xvar: clauses.append([-cvar[k], xvar[k]])
    for u in range(7):
        cap = D - degU[u]
        lits = [xvar[(u, w)] for w in range(Wsz)]
        if cap < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=cap, top_id=top, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses); top = cnf.nv
    for w in range(Wsz):
        lits = [xvar[(u, w)] for u in range(7)] + [yvar[(min(w,w2), max(w,w2))] for w2 in range(Wsz) if w2 != w]
        if D < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=D, top_id=top, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses); top = cnf.nv
    cnf = CardEnc.atleast(lits=list(cin.values()) + list(cvar.values()), bound=target, top_id=top, encoding=EncType.seqcounter)
    clauses.extend(cnf.clauses); top = cnf.nv

    GUlist = sorted(GU)
    for i in range(len(GUlist)):
        a, b = GUlist[i]
        for j in range(i + 1, len(GUlist)):
            c, d = GUlist[j]
            if len({a,b,c,d}) == 4:
                if not any(tuple(sorted((p, q))) in GU for p in (a,b) for q in (c,d)):
                    clauses.append([-cin[(a,b)], -cin[(c,d)]])
    for (a, b) in GUlist:
        for u in range(7):
            if u in (a, b) or tuple(sorted((u, a))) in GU or tuple(sorted((u, b))) in GU:
                continue
            for w in range(Wsz):
                clauses.append([-cin[(a,b)], -cvar[(u,w)], xvar[(a,w)], xvar[(b,w)]])
    for u1 in range(7):
        for u2 in range(u1 + 1, 7):
            if (u1, u2) in GU: continue
            for w1 in range(Wsz):
                for w2 in range(Wsz):
                    if w1 == w2: continue
                    clauses.append([-cvar[(u1,w1)], -cvar[(u2,w2)], xvar[(u1,w2)], xvar[(u2,w1)], yvar[(min(w1,w2), max(w1,w2))]])

    # Symmetry breaking on W: column lex order x[:, w] >=_lex x[:, w+1] (valid since W is symmetric)
    for w in range(Wsz - 1):
        # eq[0] = True; eq[u+1] <-> eq[u] & (x[u,w] == x[u,w+1]); eq[u] -> (x[u,w] >= x[u,w+1])
        eq_prev = None
        for u in range(7):
            a = xvar[(u, w)]; b = xvar[(u, w + 1)]
            if eq_prev is None:
                clauses.append([a, -b]) # a >= b
                eq_cur = top + 1; top += 1
                # eq_cur -> (a == b) and (a == b) -> eq_cur
                clauses.append([-eq_cur, -a, b])
                clauses.append([-eq_cur, a, -b])
                clauses.append([eq_cur, a, b])
                clauses.append([eq_cur, -a, -b])
            else:
                clauses.append([-eq_prev, a, -b])
                if u < 6:
                    eq_cur = top + 1; top += 1
                    clauses.append([-eq_cur, eq_prev])
                    clauses.append([-eq_cur, -a, b])
                    clauses.append([-eq_cur, a, -b])
                    clauses.append([eq_cur, -eq_prev, a, b])
                    clauses.append([eq_cur, -eq_prev, -a, -b])
            eq_prev = eq_cur

    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        cuts = 0
        for it in range(max_iters):
            if not solver.solve():
                print(f"CEGAR-SYM {name:12s} W={Wsz:2d} target={target}: UNSAT in {it} iters / {cuts} cuts ({time.time()-t0:.2f}s)", flush=True)
                return "UNSAT"
            pos = {l for l in solver.get_model() if l > 0}
            N = 7 + Wsz
            adj = [set() for _ in range(N)]
            for a, b in GU: adj[a].add(b); adj[b].add(a)
            for (u, w), v in xvar.items():
                if v in pos: adj[u].add(7 + w); adj[7 + w].add(u)
            for (w1, w2), v in yvar.items():
                if v in pos: adj[7 + w1].add(7 + w2); adj[7 + w2].add(7 + w1)
            cycs = find_all_c8s_limit(adj, limit=50)
            if not cycs:
                csize = sum(1 for v in cin.values() if v in pos) + sum(1 for v in cvar.values() if v in pos)
                print(f"!!! CEGAR-SYM {name} W={Wsz}: SAT C8-FREE |C|={csize} !!!", flush=True)
                return "SAT"
            for cyc in cycs:
                cl = []
                for i in range(8):
                    a, b = cyc[i], cyc[(i + 1) % 8]
                    if a > b: a, b = b, a
                    if a < 7 and b < 7: pass
                    elif a < 7 and b >= 7: cl.append(-xvar[(a, b - 7)])
                    else: cl.append(-yvar[(a - 7, b - 7)])
                solver.add_clause(cl)
                cuts += 1
        print(f"CEGAR-SYM {name:12s} W={Wsz:2d} target={target}: MAX_ITERS({max_iters}, {cuts} cuts) ({time.time()-t0:.2f}s)", flush=True)
        return "TIMEOUT"

for name, edges in [
    ("K6+K1", list(itertools.combinations(range(6), 2))),
    ("K5+2K1", list(itertools.combinations(range(5), 2))),
    ("K4+3K1", list(itertools.combinations(range(4), 2))),
    ("K4+K2+K1", list(itertools.combinations(range(4), 2)) + [(4, 5)]),
    ("K3+K3+K1", [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)]),
]:
    cegar_70_sym(name, edges, Wsz=9, target=43, max_iters=150)
