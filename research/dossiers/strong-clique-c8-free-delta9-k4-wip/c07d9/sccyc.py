#!/usr/bin/env python3
"""sccyc.py: SCCyc(L) certificate trees, 9 <= L <= 15 (native, Neon review pending).
Setting: vertices 0..L-1 carry a cycle 0-1-...-(L-1)-0 of C-edges (C a strong clique of G), G C8-free.
G-adjacency unknown except the cycle. SC clause for cycle edges (i,i+1),(j,j+1) with 4 distinct ends: one cross pair is a
G-edge. Tree nodes (checked by K4D9S.SCC.chk): forb c t | split v w t1 t2 | clash a b | empty i j. Writes trees.json."""
import itertools, json, sys
sys.setrecursionlimit(10000)
def key(a, b): return (a, b) if a < b else (b, a)
def clauses(L):
    out = []
    for i in range(L):
        for j in range(i + 1, L):
            i1, j1 = (i + 1) % L, (j + 1) % L
            if len({i, i1, j, j1}) < 4: continue
            out.append((i, j, [key(i, j), key(i, j1), key(i1, j), key(i1, j1)]))
    return out
def c8path(L, A, F):
    adj = {v: [w for w in range(L) if key(v, w) in A] for v in range(L)}
    def dfs(p):
        if len(p) == 8:
            if key(p[7], p[0]) not in F: return p
            return None
        for w in adj[p[-1]]:
            if w not in p:
                r = dfs(p + [w])
                if r: return r
        return None
    for s in range(L):
        r = dfs([s])
        if r: return r
    return None
stats = {'leaves': 0, 'nodes': 0}
def solve(L, A, F, CL):
    stats['nodes'] += 1
    p = c8path(L, A, F)
    if p:
        c = [p[7]] + p[:7]
        k = key(p[7], p[0])
        if k in A:
            stats['leaves'] += 1
            return ['forb', c, ['clash', k[0], k[1]]]
        return ['forb', c, solve(L, A, F | {k}, CL)]
    best = None
    for (i, j, ps) in CL:
        if any(q in A for q in ps): continue
        free = [q for q in ps if q not in F]
        if not free:
            stats['leaves'] += 1
            return ['empty', i, j]
        if best is None or len(free) < len(best[2]): best = (i, j, free)
    if best is None: raise Exception('OPEN L=%d A=%s F=%s' % (L, sorted(A), sorted(F)))
    i, j, free = best
    q = free[0]
    if len(free) == 1:
        stats['leaves'] += 1
        return ['split', q[0], q[1], solve(L, A | {q}, F, CL), ['empty', i, j]]
    return ['split', q[0], q[1], solve(L, A | {q}, F, CL), solve(L, A, F | {q}, CL)]
out = {}
for L in range(9, 16):
    stats['leaves'] = stats['nodes'] = 0
    A = {key(i, (i + 1) % L) for i in range(L)}
    t = solve(L, A, set(), clauses(L))
    out[L] = t
    print(L, stats, flush=True)
json.dump(out, open('trees.json', 'w'))
