# common.py: Python mirrors of the K4D9P (4,3) job-layer functions at Δ = 9 (capU, closesU, boxVecs, classOK residual,
# isAut/permV), the 11 F representatives (atlas order, = REPS), and the job table (Q, F) -> kind.
# (k4d9 B1 (4,3) link; native, Neon review pending)
import itertools, json, os, collections
import networkx as nx
D = 9
atlas = nx.graph_atlas_g()
GI4 = [gi for gi, g in enumerate(atlas) if g.number_of_nodes() == 4]
REPS = [sorted([min(a, b), max(a, b)] for a, b in atlas[gi].edges()) for gi in GI4]
assert len(REPS) == 11
def isF(F, x, y): return any((a == x and b == y) or (a == y and b == x) for a, b in F)
def dF(F, x): return sum(1 for a, b in F if a == x or b == x)
def capU(F, x): return max(0, D - max(0, 3 - dF(F, x)))
def cSL(F, m, x, y): return max(0, min(m[x], m[y]) - 2) if isF(F, x, y) else 0
def rB(F, m, x, y):
    best = cSL(F, m, x, y)
    for v in range(4):
        if v != x and v != y and isF(F, x, v) and isF(F, y, v): best = max(best, max(0, cSL(F, m, x, v) + cSL(F, m, y, v) - capU(F, v)))
    return best
ORD = [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1]]
def closesU(F, m):
    for o in ORD:
        rs = sorted(rB(F, m, o[i], o[(i + 1) % 4]) for i in range(4))
        if all(rs[i] >= i + 1 for i in range(4)): return True
    return False
def box(c, need):
    out = []
    for a in range(c[0] + 1):
        for b in range(c[1] + 1):
            for d in range(c[2] + 1):
                if a + b + d <= need and need - (a + b + d) <= c[3]: out.append([a, b, d, need - (a + b + d)])
    return out
def need(F, E): return 37 + len(F) - E
def resid(F, E):
    if need(F, E) < 0: return [], 0
    cap = [capU(F, x) for x in range(4)]; B = box(cap, need(F, E)); return [m for m in B if not closesU(F, m)], len(B)
PERMS4 = [list(p) for p in itertools.permutations(range(4))]
def isAut(F, p): return all(isF(F, p[x], p[y]) == isF(F, x, y) for x in range(4) for y in range(4))
def permV(p, m): return [m[p[x]] for x in range(4)]
def lp(ps): return '[' + ', '.join('(%d, %d)' % tuple(p) for p in ps) + ']'
def ln(xs): return '[' + ', '.join(str(x) for x in xs) + ']'
def lln(x): return '[' + ', '.join(ln(y) for y in x) + ']'
def jF(F): return json.dumps(F).replace(' ', '')
