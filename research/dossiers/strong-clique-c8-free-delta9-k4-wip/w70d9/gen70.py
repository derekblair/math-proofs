#!/usr/bin/env python3
"""gen70.py — NTree certificates for cell (7,0) at Δ = 9 over the 1044 classes L7 of cls7.json (Architecture B;
native, Neon review pending). Checker semantics mirror K4D9H7.Chk exactly (see chk() below). Output trees70.json."""
import json, itertools, sys
D = json.load(open('cls7.json')); L7 = D['L']['7']
def adj(g, a, b):
    if a < b: return (g[b] >> a) & 1
    if b < a: return (g[a] >> b) & 1
    return 0
def bF(g, i, j): return 1 if i == j or adj(g, i, j) else 0
def capL(g): return [2 + sum(bF(g, i, j) for j in range(7)) for i in range(7)]
def need(g): return 22 + sum(bF(g, a, b) for b in range(7) for a in range(b))
def prop(nd, lo, hi):
    s = sum(hi); return [max(lo[i], max(0, nd - (s - hi[i]))) for i in range(7)]
def nod(xs): return len(set(xs)) == len(xs)
# ---- leaf witness checks (exact mirror of the Lean Props, with n replaced by lo) ----
def wok(g, lo, w):
    b = lambda i, j: bF(g, i, j); cap = capL(g); t = w[0]; a = w[1:]
    if t == 'cyc':
        cl, el = a; L = len(cl)
        if not (3 <= L and nod(cl) and nod(el) and all(0 <= e < L for e in el) and L + len(el) == 8): return False
        for i in range(L):
            if (i in el) != (b(cl[i], cl[(i + 1) % L]) == 1): return False
        return all(k + 3 <= lo[cl[e]] and k + 3 <= lo[cl[(e + 1) % L]] for k, e in enumerate(el))
    if t == 'k13p':
        u0, x, y, z, v, rx, ry, rz = a
        return (nod([v, u0, x, y, z]) and b(u0, x) == 0 and b(u0, y) == 0 and b(u0, z) == 0 and b(v, x) == 1 and b(v, y) == 1
                and b(v, z) == 1 and rx + 2 <= lo[x] and rx + 2 <= lo[v] and ry + 2 <= lo[y] and ry + 2 <= lo[v] and rz + 2 <= lo[z]
                and rz + 2 <= lo[v] and 3 <= rx and 3 <= ry and 3 <= rz and cap[v] < rx + ry + rz)
    if t == 'p3w':
        v, a_, c, d, ra, rc, rd = a
        return (nod([v, a_, c, d]) and b(v, a_) == 1 and b(v, c) == 1 and b(v, d) == 1 and ra + 2 <= lo[a_] and ra + 2 <= lo[v]
                and rc + 2 <= lo[c] and rc + 2 <= lo[v] and rd + 2 <= lo[d] and rd + 2 <= lo[v] and 4 <= ra and 3 <= rc and 3 <= rd
                and (4 <= rc or 4 <= rd) and cap[v] < ra + rc and cap[v] < ra + rd)
    if t == 'p50':
        v, x, y, p1, p2, p3 = a
        return (nod([v, x, p1, p2, p3, y]) and b(v, x) == 1 and b(v, y) == 1 and b(x, p1) == 0 and b(p1, p2) == 0 and b(p2, p3) == 0
                and b(p3, y) == 0 and 3 <= lo[v] and 3 <= lo[x] and 3 <= lo[y])
    if t == 'p51e':
        v, x, y, p, q, r = a
        return (nod([v, x, p, q, y]) and b(v, x) == 1 and b(v, y) == 1 and b(x, p) == 1 and b(p, q) == 0 and b(q, y) == 0
                and r + 2 <= lo[x] and r + 2 <= lo[p] and 4 <= r and 3 <= lo[v] and 3 <= lo[x] and 3 <= lo[y])
    if t == 'p51m':
        v, x, y, p, q, r = a
        return (nod([v, x, p, q, y]) and b(v, x) == 1 and b(v, y) == 1 and b(x, p) == 0 and b(p, q) == 1 and b(q, y) == 0
                and r + 2 <= lo[p] and r + 2 <= lo[q] and 4 <= r and 3 <= lo[v] and 3 <= lo[x] and 3 <= lo[y])
    if t == 'p52':
        v, x, y, p, r1, r2 = a
        return (nod([v, x, p, y]) and b(v, x) == 1 and b(v, y) == 1 and b(x, p) == 1 and b(p, y) == 1 and r1 + 2 <= lo[x]
                and r1 + 2 <= lo[p] and r2 + 2 <= lo[p] and r2 + 2 <= lo[y] and 4 <= r1 and 5 <= r2 and 3 <= lo[v] and 3 <= lo[x] and 3 <= lo[y])
    if t == 'p54':
        v, x, y, p1, p2, p3, q1, q2 = a
        return (nod([v, x, p1, p2, p3, y]) and nod([v, x, q1, q2, y]) and b(v, x) == 1 and b(v, y) == 1 and b(x, p1) == 0
                and b(p1, p2) == 0 and b(p2, p3) == 0 and b(p3, y) == 0 and b(x, q1) == 0 and b(q1, q2) == 0 and b(q2, y) == 0
                and 2 <= lo[v] and 2 <= lo[x] and 3 <= lo[y])
    if t == 'p4e':
        v1, v2, a1, a2, q1, q2 = a
        return (nod([v1, v2, a1, q1, q2, a2]) and b(v1, v2) == 0 and b(a1, a2) == 0 and b(v1, a1) == 1 and b(v2, a2) == 1
                and b(a1, q1) == 0 and b(q1, q2) == 0 and b(q2, a2) == 0 and 3 <= lo[v1] and 3 <= lo[v2] and 3 <= lo[a1]
                and 3 <= lo[a2] and (4 <= lo[v1] or 4 <= lo[v2] or 4 <= lo[a1] or 4 <= lo[a2]))
    return False
def chk(g, nd, lo, hi, t):
    lo2 = prop(nd, lo, hi)
    if t[0] == 'I': return sum(hi) < nd or any(hi[i] < lo2[i] for i in range(7))
    if t[0] == 'S':
        _, u, c, l, r = t
        if not (0 <= u < 7): return False
        h1 = list(hi); h1[u] = max(0, c - 1); l1 = list(lo2); l1[u] = c
        return chk(g, nd, lo2, h1, l) and chk(g, nd, l1, hi, r)
    return wok(g, lo2, t[1])
# ---- per-graph candidate instances (structure only) ----
def instances(g):
    b = lambda i, j: bF(g, i, j); V = range(7); I = []
    for L in range(4, 8):
        for cl in itertools.permutations(V, L):
            if cl[0] != min(cl) or cl[1] > cl[-1]: continue
            el = [i for i in range(L) if b(cl[i], cl[(i + 1) % L]) == 1]
            if L + len(el) == 8: I.append(('cyc', list(cl), el))
    for u0, x, y, z, v in itertools.permutations(V, 5):
        if x < y < z and all(b(u0, w) == 0 and b(v, w) == 1 for w in (x, y, z)): I.append(('k13p', u0, x, y, z, v))
    for v, a, c, d in itertools.permutations(V, 4):
        if c < d and all(b(v, w) == 1 for w in (a, c, d)): I.append(('p3w', v, a, c, d))
    for v, x, p1, p2, p3, y in itertools.permutations(V, 6):
        if x < y and b(v, x) == 1 and b(v, y) == 1 and b(x, p1) == 0 and b(p1, p2) == 0 and b(p2, p3) == 0 and b(p3, y) == 0:
            I.append(('p50', v, x, y, p1, p2, p3))
    for v, x, p, q, y in itertools.permutations(V, 5):
        if b(v, x) == 1 and b(v, y) == 1 and b(q, y) == 0:
            if b(x, p) == 1 and b(p, q) == 0: I.append(('p51e', v, x, y, p, q))
            if b(x, p) == 0 and b(p, q) == 1: I.append(('p51m', v, x, y, p, q))
    for v, x, p, y in itertools.permutations(V, 4):
        if b(v, x) == 1 and b(v, y) == 1 and b(x, p) == 1 and b(p, y) == 1: I.append(('p52', v, x, y, p))
    for v, x, p1, p2, p3, y in itertools.permutations(V, 6):
        if b(v, x) == 1 and b(v, y) == 1 and b(x, p1) == 0 and b(p1, p2) == 0 and b(p2, p3) == 0 and b(p3, y) == 0:
            for q1, q2 in itertools.permutations([w for w in V if w not in (v, x, y)], 2):
                if b(x, q1) == 0 and b(q1, q2) == 0 and b(q2, y) == 0: I.append(('p54', v, x, y, p1, p2, p3, q1, q2)); break
    for v1, v2, a1, q1, q2, a2 in itertools.permutations(V, 6):
        if b(v1, v2) == 0 and b(a1, a2) == 0 and b(v1, a1) == 1 and b(v2, a2) == 1 and b(a1, q1) == 0 and b(q1, q2) == 0 and b(q2, a2) == 0:
            I.append(('p4e', v1, v2, a1, a2, q1, q2))
    return I
def realize(g, lo, ins):
    """turn a structural instance into a witness valid at lo (or None)"""
    t = ins[0]
    if t == 'cyc':
        cl, el = ins[1], ins[2]; L = len(cl)
        m = lambda e: min(lo[cl[e]], lo[cl[(e + 1) % L]])
        el = sorted(el, key=m); w = ('cyc', cl, el)
    elif t == 'k13p':
        u0, x, y, z, v = ins[1:]
        w = (t, u0, x, y, z, v, min(lo[x], lo[v]) - 2, min(lo[y], lo[v]) - 2, min(lo[z], lo[v]) - 2)
    elif t == 'p3w':
        v, a, c, d = ins[1:]; w = (t, v, a, c, d, min(lo[a], lo[v]) - 2, min(lo[c], lo[v]) - 2, min(lo[d], lo[v]) - 2)
    elif t in ('p51e', 'p51m'): w = ins + (4,)
    elif t == 'p52': w = ins + (4, 5)
    else: w = ins
    return w if wok(g, lo, w) else None
def fastok(lo, cap, ins):
    t = ins[0]
    if t == 'cyc':
        cl, el = ins[1], ins[2]; L = len(cl)
        ms = sorted(min(lo[cl[e]], lo[cl[(e + 1) % L]]) for e in el)
        return all(m >= k + 3 for k, m in enumerate(ms))
    if t == 'k13p':
        u0, x, y, z, v = ins[1:]
        r = [min(lo[w], lo[v]) - 2 for w in (x, y, z)]
        return min(r) >= 3 and cap[v] < sum(r)
    if t == 'p3w':
        v, a, c, d = ins[1:]
        ra, rc, rd = [min(lo[w], lo[v]) - 2 for w in (a, c, d)]
        return ra >= 4 and rc >= 3 and rd >= 3 and (rc >= 4 or rd >= 4) and cap[v] < ra + rc and cap[v] < ra + rd
    if t == 'p50': v, x, y = ins[1:4]; return lo[v] >= 3 and lo[x] >= 3 and lo[y] >= 3
    if t == 'p51e': v, x, y, p, q = ins[1:]; return lo[x] >= 6 and lo[p] >= 6 and lo[v] >= 3 and lo[y] >= 3
    if t == 'p51m': v, x, y, p, q = ins[1:]; return lo[p] >= 6 and lo[q] >= 6 and lo[v] >= 3 and lo[x] >= 3 and lo[y] >= 3
    if t == 'p52': v, x, y, p = ins[1:]; return lo[x] >= 6 and lo[p] >= 7 and lo[y] >= 7 and lo[v] >= 3
    if t == 'p54': v, x, y = ins[1:4]; return lo[v] >= 2 and lo[x] >= 2 and lo[y] >= 3
    if t == 'p4e':
        q = [lo[w] for w in ins[1:5]]; return min(q) >= 3 and max(q) >= 4
CAP = None
def leaf(g, lo, I):
    for ins in I:
        if fastok(lo, CAP, ins):
            w = realize(g, lo, ins)
            assert w is not None, ins
            return w
    return None
def closes(g, nd, lo, hi, I):
    lo2 = prop(nd, lo, hi)
    if sum(hi) < nd or any(hi[i] < lo2[i] for i in range(7)): return ('I',)
    w = leaf(g, lo2, I)
    return ('L', w) if w is not None else None
def build(g, nd, lo, hi, I, depth=0):
    c0 = closes(g, nd, lo, hi, I)
    if c0: return c0
    lo2 = prop(nd, lo, hi)
    best = None
    for u in range(7):
        for c in sorted({lo2[u] + 1, (lo2[u] + hi[u] + 1) // 2, hi[u]}):
            if not (lo2[u] < c <= hi[u]): continue
            h1 = list(hi); h1[u] = c - 1; l1 = list(lo2); l1[u] = c
            sc = (closes(g, nd, lo2, h1, I) is not None) + (closes(g, nd, l1, hi, I) is not None)
            key = (sc, -(hi[u] - lo2[u]), c)
            if best is None or key > best[0]: best = (key, u, c)
    if best is None: raise RuntimeError('stuck %s %s %s' % (g, lo2, hi))
    _, u, c = best
    h1 = list(hi); h1[u] = c - 1; l1 = list(lo2); l1[u] = c
    return ('S', u, c, build(g, nd, lo2, h1, I, depth + 1), build(g, nd, l1, hi, I, depth + 1))
def nleaves(t): return nleaves(t[3]) + nleaves(t[4]) if t[0] == 'S' else 1
if __name__ == '__main__':
    import os
    a, b = int(sys.argv[1]), int(sys.argv[2]); out = 'trees70_%d_%d.jsonl' % (a, b)
    done = set()
    if os.path.exists(out):
        for l in open(out): done.add(json.loads(l)[0])
    f = open(out, 'a'); tot = 0
    for j in range(a, min(b, len(L7))):
        if j in done: continue
        g = L7[j]; nd = need(g); CAP = capL(g)
        I = [ins for ins in instances(g) if fastok(CAP, CAP, ins)]
        t = build(g, nd, [0] * 7, CAP, I)
        assert chk(g, nd, [0] * 7, CAP, t), j
        f.write(json.dumps([j, t]) + '\n'); f.flush(); tot += nleaves(t)
    print('DONE', a, b, tot)
