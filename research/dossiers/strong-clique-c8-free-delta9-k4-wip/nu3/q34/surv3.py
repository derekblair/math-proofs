#!/usr/bin/env python3
"""surv3.py [tag] [from] [to]: survey check43 (NU=3) over the (3,4) survivor classes (native, Neon review pending).
For each class Q (rows), each F in REPS3, each box vector m (sum = need = 40+|F|-E, m_x <= capU F x): run recL; print open ones."""
import sys, json, time
from ctx3 import Ctx, capU, popc
D = json.load(open('q34data.json'))
REPS3 = [[], [(0, 1)], [(0, 1), (0, 2)], [(0, 1), (0, 2), (1, 2)]]
def rows2cq(g): return [(a, b) for b in range(len(g)) for a in range(b) if (g[b] >> a) & 1]
def box(F, need):
    c = [capU(F, x) for x in range(3)]
    return [[a, b, need - a - b] for a in range(c[0] + 1) for b in range(c[1] + 1) if a + b <= need and need - a - b <= c[2]]
def check43(q, cq, F, m):
    c = Ctx(q, cq, F, m); o = c.order()
    def cond(a, la, asg): return popc(la) + c.degQ[a] <= 9 and c.r1(a, la, a, la) and all(c.r1(a, la, p[0], p[1]) for p in asg)
    def rec(rest, asg):
        if not rest: return c.wcheck(asg)
        a = rest[0]
        return any(cond(a, la, asg) and rec(rest[1:], [(a, la)] + asg) for la in range(8))
    return rec(o, [])
if __name__ == '__main__':
    tag = sys.argv[1]; L = D['L'][tag]; fr = int(sys.argv[2]); to = min(int(sys.argv[3]), len(L))
    for j in range(fr, to):
        g = L[j]; q = len(g); cq = rows2cq(g); E = len(cq); t = time.time(); op = []; nv = 0
        for F in REPS3:
            for m in box(F, 40 + len(F) - E):
                nv += 1
                if check43(q, cq, F, m): op.append((len(F), m))
        print(tag, j, 'E', E, 'vecs', nv, 'open', len(op), op[:6], '%.1fs' % (time.time() - t), flush=True)
