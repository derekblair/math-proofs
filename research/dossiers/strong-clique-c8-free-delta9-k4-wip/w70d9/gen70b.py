#!/usr/bin/env python3
"""gen70b.py — goal-directed NTree search for cell (7,0) at Δ = 9 (same checker as gen70.py; native, Neon review pending).
Split on a coordinate requirement of the cheapest witness still feasible at the box's upper bounds."""
import json, sys, os
import gen70 as G
def reqs(ins, lo, hi, cap):
    """componentwise-minimal lower bounds (dict) making ins hold, within hi; None if infeasible at hi"""
    t = ins[0]
    if t == 'cyc':
        cl, el = ins[1], ins[2]; L = len(cl)
        ed = [(cl[e], cl[(e + 1) % L]) for e in el]
        # order edges by min(hi) ascending: k-th needs k+3 on both ends
        ed.sort(key=lambda ab: (min(hi[ab[0]], hi[ab[1]]), min(lo[ab[0]], lo[ab[1]])))
        r = {}
        for k, (a, b) in enumerate(ed):
            for x in (a, b): r[x] = max(r.get(x, 0), k + 3)
    elif t == 'p50': v, x, y = ins[1:4]; r = {v: 3, x: 3, y: 3}
    elif t == 'p54': v, x, y = ins[1:4]; r = {v: 2, x: 2, y: 3}
    elif t == 'p51e': v, x, y, p, q = ins[1:]; r = {v: 3, x: 6, y: 3, p: 6}
    elif t == 'p51m': v, x, y, p, q = ins[1:]; r = {v: 3, x: 3, y: 3, p: 6, q: 6}
    elif t == 'p52': v, x, y, p = ins[1:]; r = {v: 3, x: 6, y: 7, p: 7}
    elif t == 'p4e':
        best = None
        for hot in ins[1:5]:
            r = {w: 3 for w in ins[1:5]}; r[hot] = 4
            if all(hi[w] >= m for w, m in r.items()):
                k = sum(max(0, m - lo[w]) for w, m in r.items())
                if best is None or k < best[0]: best = (k, r)
        return None if best is None else best[1]
    elif t in ('k13p', 'p3w'):
        if t == 'k13p': u0, x, y, z, v = ins[1:]; ws = (x, y, z); mins = (3, 3, 3)
        else: v, a, c, d = ins[1:]; ws = (a, c, d); mins = (4, 3, 3)
        if not G.fastok(hi, cap, ins): return None
        # start from max(lo-based r, mins) and raise the slackest until satisfied (checking at hi)
        rr = [max(mn, min(lo[w], lo[v]) - 2) for w, mn in zip(ws, mins)]
        hr = [min(hi[w], hi[v]) - 2 for w in ws]
        def ok(rr):
            if t == 'k13p': return min(rr) >= 3 and cap[v] < sum(rr)
            ra, rc, rd = rr; return ra >= 4 and rc >= 3 and rd >= 3 and (rc >= 4 or rd >= 4) and cap[v] < ra + rc and cap[v] < ra + rd
        it = 0
        while not ok(rr) and it < 40:
            k = max(range(3), key=lambda i: hr[i] - rr[i])
            if hr[k] <= rr[k]: return None
            rr[k] += 1; it += 1
        if not ok(rr) or any(rr[i] > hr[i] for i in range(3)): return None
        r = {v: max(rr) + 2}
        for w, x in zip(ws, rr): r[w] = max(r.get(w, 0), x + 2)
    if any(hi[w] < m for w, m in r.items()): return None
    return r
def build(g, nd, lo, hi, I, cap):
    c0 = G.closes(g, nd, lo, hi, I)
    if c0: return c0
    lo2 = G.prop(nd, lo, hi)
    best = None
    for ins in I:
        r = reqs(ins, lo2, hi, cap)
        if r is None: continue
        un = [(w, m) for w, m in r.items() if lo2[w] < m]
        if not un: continue
        key = (len(un), sum(m - lo2[w] for w, m in un))
        if best is None or key < best[0]: best = (key, un)
    if best is None:
        # fallback: bisect the widest coordinate
        u = max(range(7), key=lambda i: hi[i] - lo2[i]); c = (lo2[u] + hi[u] + 1) // 2
    else:
        u, c = max(best[1], key=lambda wm: (hi[wm[0]] - wm[1], wm[1] - lo2[wm[0]]))
    if not (lo2[u] < c <= hi[u]): raise RuntimeError('bad split')
    h1 = list(hi); h1[u] = c - 1; l1 = list(lo2); l1[u] = c
    return ('S', u, c, build(g, nd, lo2, h1, I, cap), build(g, nd, l1, hi, I, cap))
if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2]); out = 'trees70b_%d_%d.jsonl' % (a, b)
    done = set()
    if os.path.exists(out):
        for l in open(out): done.add(json.loads(l)[0])
    f = open(out, 'a'); tot = 0
    for j in range(a, min(b, len(G.L7))):
        if j in done: continue
        g = G.L7[j]; nd = G.need(g); cap = G.capL(g); G.CAP = cap
        I = [ins for ins in G.instances(g) if G.fastok(cap, cap, ins)]
        t = build(g, nd, [0] * 7, cap, I, cap)
        assert G.chk(g, nd, [0] * 7, cap, t), j
        f.write(json.dumps([j, t]) + '\n'); f.flush(); tot += G.nleaves(t)
    print('DONE', a, b, tot)
