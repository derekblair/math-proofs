"""Δ=10 (7,0): exact n-decision trees at the FAIL/nsplit leaves of the weak bit tree (native, Neon review pending).
Bits: 1 = G-edge, 0 = F. Closers: weight-8 cycles with an F-step order (t+3 ≤ n at both ends of step o[t]),
K4Cl / K4PCl (Lemma K4P / K4P'), C5Cl (class 5), C1Cl (class 1)."""
import itertools, pickle, sys, collections
import w70lib10 as w
PAIRS, IDX = w.PAIRS, w.IDX
def adj(bits, x, y): return bits[IDX[(min(x, y), max(x, y))]] == 1
def caps(bits): return [4 + sum(1 for y in range(7) if y != x and not adj(bits, x, y)) for x in range(7)]
def need(bits): return 29 + sum(1 for e in range(21) if bits[e] == 0)
def feasible(bits, p):
    c = caps(bits); nd = need(bits); out = []
    def rec(i, prev, cur, s):
        if i == 7:
            if s >= nd: out.append(tuple(cur))
            return
        lo, hi = (5, min(prev, c[i])) if i < p else (0, min(prev, c[i], 4))
        for v in range(lo, hi + 1):
            if s + v + sum(min(v, c[j], 4 if j >= p else 99) for j in range(i + 1, 7)) < nd: continue
            rec(i + 1, v, cur + [v], s + v)
    rec(0, 99, [], 0); return out
def closers(bits):
    cl = []
    for c, ed in w.CYC:
        L = len(c); fpos = [i for i in range(L) if bits[ed[i]] == 0]
        if L + len(fpos) != 8: continue
        for o in itertools.permutations(fpos):
            b = collections.defaultdict(int)
            for t, i in enumerate(o):
                for x in (c[i], c[(i + 1) % L]): b[x] = max(b[x], t + 3)
            cl.append(('cyc', (c, o), dict(b), None))
    V = range(7)
    for K in itertools.combinations(V, 4):
        if not all(adj(bits, a, b) for a, b in itertools.combinations(K, 2)): continue
        for v in V:
            if v in K: continue
            if all(not adj(bits, v, k) for k in K):
                cl.append(('k4', (K, v), {x: 5 for x in K + (v,)}, [(k, v) for k in K]))
            nb = [k for k in K if adj(bits, v, k)]
            if len(nb) == 1:
                k0 = nb[0]; rest = [k for k in K if k != k0]
                for x, y, z in itertools.permutations(rest):
                    if y > z: continue
                    cl.append(('k4p', (k0, x, y, z, v), {x: 5, z: 5, v: 5}, [(y, v), (z, v)]))
    for a0 in V:
        for a4 in V:
            if a4 == a0: continue
            for a5, a6 in itertools.permutations([x for x in V if x not in (a0, a4)], 2):
                if a5 > a6: continue
                if adj(bits, a4, a5) and adj(bits, a4, a6) and not adj(bits, a0, a4) and not adj(bits, a0, a5) and not adj(bits, a0, a6):
                    cl.append(('c5', (a0, a4, a5, a6), {a0: 10, a4: 8, a5: 9, a6: 9}, None))
    for a0, a1 in itertools.permutations(V, 2):
        if not adj(bits, a0, a1): continue
        oth = [x for x in V if x not in (a0, a1)]
        for T3 in itertools.combinations(oth, 3):
            r56 = [x for x in oth if x not in T3]; a5, a6 = r56
            if not all(adj(bits, a0, t) and adj(bits, a1, t) for t in T3): continue
            if not adj(bits, a5, a6): continue
            if not all(not adj(bits, a5, t) and not adj(bits, a6, t) for t in T3): continue
            a2, a3, a4 = T3
            for x, y, z in ((a2, a3, a4), (a2, a4, a3), (a3, a4, a2)):
                if adj(bits, x, y): continue
                cl.append(('c1', (a0, a1, x, y, z, a5, a6), {x: 8, y: 8, z: 8, a5: 3, a6: 3}, None))
    return cl
THR = {'k4': 10, 'k4p': 9}  # |N(v)| ≤ 10; K4P': |N(v) − k0| ≤ 9
def covers(cl, S):
    kind, args, b, ex = cl
    for x, lb in b.items():
        if min(n[x] for n in S) < lb: return None
    if ex is None: return ()
    rs = tuple(min(min(n[k] - 2, n[v] - 2) for n in S) for k, v in ex)
    return rs if sum(rs) > THR[kind] else None
def score(cl, n):
    kind, args, b, ex = cl
    if any(n[x] < lb for x, lb in b.items()): return False
    if ex is None: return True
    return sum(min(n[k] - 2, n[v] - 2) for k, v in ex) > THR[kind]
def build(S, CL):
    if not S: return ('empty',)
    for cl in CL:
        r = covers(cl, S)
        if r is not None: return ('close', cl, r)
    best = max(CL, key=lambda cl: sum(score(cl, n) for n in S), default=None)
    if best is None or sum(score(best, n) for n in S) == 0: return ('OPEN', S[:3])
    kind, args, b, ex = best
    atoms = [(x, lb) for x, lb in b.items() if min(n[x] for n in S) < lb]
    if not atoms and ex is not None:
        for k, v in ex:
            for x in (k, v):
                vals = sorted(set(n[x] for n in S))
                if len(vals) > 1: atoms.append((x, vals[1]))
    x, c = atoms[0]
    S1 = [n for n in S if n[x] >= c]; S0 = [n for n in S if n[x] < c]
    if not S1 or not S0: return ('OPEN', S[:3])
    return ('split', x, c, build(S0, CL), build(S1, CL))
def leaves(t): return leaves(t[3]) + leaves(t[4]) if t[0] == 'split' else 1
def opens(t): return opens(t[3]) + opens(t[4]) if t[0] == 'split' else (1 if t[0] == 'OPEN' else 0)
def walk(t, bits, p, out):
    if t[0] == 'split':
        e = t[1]
        for v, sub in ((1, t[2]), (0, t[3])):
            bits[e] = v; walk(sub, bits, p, out); bits[e] = None
    elif t[0] in ('FAIL', 'nsplit'):
        out.append((tuple(bits), p))
if __name__ == '__main__':
    stats = collections.Counter(); res = {}
    for p in range(2, 8):
        tree = pickle.load(open(f'tree10_p{p}.pkl', 'rb')); L = []
        walk(tree, [None] * 21, p, L)
        for bits, pp in L:
            S = feasible(bits, pp); CL = closers(bits)
            t = build(S, CL); res[(bits, pp)] = t
            stats['leaves'] += 1; stats['nodes'] += leaves(t); o = opens(t); stats['open'] += o
            if o: print('OPEN', pp, bits, t if leaves(t) < 4 else '', flush=True)
        print('p', p, dict(stats), flush=True)
    pickle.dump(res, open('exact10.pkl', 'wb'))
