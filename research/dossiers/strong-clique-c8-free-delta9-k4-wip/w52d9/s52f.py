# s52b.py (from w61d9/s61b.py): (5,2) bands E = 5..10, all T = 2 exterior shapes; orig: (6,1) bands E = 2, 3 at Δ = 9 (native, Neon review pending). The s61 tree (Σ n ≥ 28 + |F| − E, closers: weight-8
# cycle SDR, K4PCap 4-/3-set) where a full-bits leaf whose n-set S has no closer is refined by n-splits until a genU(6) job
# (F, m = componentwise min of S, Q = P3 / K3) closes under ctx6 (mirror of the K4D9U6 checker). Leaves: ('job', F, m).
import os, sys, pickle, collections
E = int(os.environ['E']); os.environ['NEED'] = str(33 - E)
import s52 as s61
from s52 import N, V, NP, PAIRS, feas, closers, covers, score, CYC
from ctx5 import Ctx, capU
import shapes52
K4E = (4, ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3)))
K4 = (4, ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)))
K5 = (5, tuple((a, b) for a in range(5) for b in range(a + 1, 5)))
SH = [K4E, K4] if E <= 8 else [K4]   # s52f: E = 10 => exterior is exactly K5: a job closes by K4 or else by K5 (SHAPE52F records which)
GCACHE = {}
def genU_closed(F, m):
    key = (F, m)
    if key in GCACHE: return GCACHE[key]
    r = all(genU_closed1(q, list(cq), F, m) for q, cq in SH)
    if not r and E == 10:
        r = genU_closed1(K5[0], list(K5[1]), F, m)
        if r: SHAPE52F[key] = 'K5'
    elif r and E == 10: SHAPE52F[key] = 'K4'
    GCACHE[key] = r; return r
SHAPE52F = {}
def genU_closed1(q, cq, F, m):
    c = Ctx(q, cq, list(F), list(m)); order = c.order()
    def rec(d, asg):
        if d == q: return c.wcheck(asg)
        a = order[d]
        for la in range(2 ** N):
            if not c.cond(a, la, asg): continue
            na = [(a, la)] + asg
            if any(c.cnt(na, u) > capU(list(F), u) for u in range(N)): continue
            if rec(d + 1, na): return True
        return False
    return not rec(0, [])
ST = collections.Counter()
def nbuild2(S, CL, F):
    if not S: return ('empty',)
    for cl in CL:
        r = covers(cl, S)
        if r is not None: ST[cl[0]] += 1; return ('close', cl, r)
    m = tuple(min(n[x] for n in S) for x in V)
    if genU_closed(F, m): ST['job'] += 1; return ('job', F, m)
    best = None
    for x in V:
        vals = sorted(set(n[x] for n in S))
        if len(vals) > 1:
            c = vals[len(vals) // 2]
            if best is None or len(vals) > best[2]: best = (x, c, len(vals))
    if best is None: raise Exception('OPEN genU job %s %s' % (F, m))
    x, c, _ = best
    S1 = [n for n in S if n[x] >= c]; S0 = [n for n in S if n[x] < c]
    return ('nsplit', x, c, nbuild2(S0, CL, F), nbuild2(S1, CL, F))
def solve(bits):
    S = feas(bits)
    if not S: ST['empty'] += 1; return ('empty',)
    CL = closers(bits)
    for cl in CL:
        r = covers(cl, S)
        if r is not None: ST[cl[0]] += 1; return ('close', cl, r)
    unk = [e for e in range(NP) if bits[e] is None]
    if not unk:
        F = tuple(PAIRS[e] for e in range(NP) if bits[e] == 1)
        return nbuild2(S, CL, F)
    sc = collections.Counter()
    for c, ed in CYC:
        u = [e for e in ed if bits[e] is None]
        if len(u) == 1: sc[u[0]] += 1
    e = max(unk, key=lambda x: (sc[x], -x))
    res = []
    for v in (0, 1):
        bits[e] = v; res.append(solve(bits)); bits[e] = None
    return ('split', e, res[0], res[1])
def leaves(t):
    if t[0] == 'split': return leaves(t[2]) + leaves(t[3])
    if t[0] == 'nsplit': return leaves(t[3]) + leaves(t[4])
    return 1
def coll(t, acc):
    if t[0] == 'split': coll(t[2], acc); coll(t[3], acc)
    elif t[0] == 'nsplit': coll(t[3], acc); coll(t[4], acc)
    elif t[0] == 'job': acc.add((t[1], t[2]))
    return acc
if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    t = solve([None] * NP)
    J = sorted(coll(t, set()))
    print('E', E, 'leaves', leaves(t), dict(ST), 'distinct jobs', len(J), flush=True)
    for j in J: print('  job', j)
    pickle.dump(SHAPE52F, open('shape52f_e%d.pkl' % E, 'wb'))
    pickle.dump((t, J), open('tree52f_e%d.pkl' % E, 'wb'))
