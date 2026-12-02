#!/usr/bin/env python3
"""Ham-cycle certificate on 8 vertices, <= 8 non-edges, min degree >= 3 (deg leaf); build2-style heuristic. native, Neon review pending."""
import itertools, sys, pickle
from collections import Counter
sys.setrecursionlimit(10000)
n, K, D = 8, 8, 5
cyc = [(0,) + p for p in itertools.permutations(range(1, n)) if p[0] < p[-1]]
CP = [tuple(tuple(sorted((c[i], c[(i+1) % n]))) for i in range(n)) for c in cyc]
def build(A, F, live):
    if len(F) > K: return ('cnt',)
    for v in range(n):
        if sum(1 for p in F if v in p) >= D: return ('deg', v)
    nl = []
    for i in live:
        ps = CP[i]
        if any(p in F for p in ps): continue
        und = [p for p in ps if p not in A]
        if not und: return ('wit', list(cyc[i]))
        nl.append((i, und))
    m = min(len(u) for _, u in nl)
    cnt = Counter(p for _, u in nl for p in u)
    a, b = max((p for _, u in nl if len(u) == m for p in u), key=lambda p: cnt[p])
    L = [i for i, _ in nl]
    return ('split', a, b, build(A | {(a, b)}, F, L), build(A, F | {(a, b)}, L))
def leaves(t): return 1 if t[0] != 'split' else leaves(t[3]) + leaves(t[4])
t = build(frozenset(), frozenset(), list(range(len(cyc))))
print('leaves', leaves(t))
pickle.dump(t, open('tree8d.pkl', 'wb'))
