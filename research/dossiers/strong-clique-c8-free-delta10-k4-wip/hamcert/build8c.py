#!/usr/bin/env python3
"""Certificate tree: every graph on n=8 vertices with <= K non-edges and min degree >= 3 has a Hamilton cycle
(Erdős 1962 bound: non-Hamiltonian with δ ≥ 3 has ≤ 19 edges). Leaves: ('wit', cycle) | ('cnt',) | ('deg', v).
native, Neon review pending."""
import itertools, sys, pickle
sys.setrecursionlimit(10000)
n, K, D = 8, 8, 5          # D = non-edges at a vertex that force degree <= 2
cyc = [ (0,) + p for p in itertools.permutations(range(1, n)) if p[0] < p[-1] ]
def pairs(c): return [tuple(sorted((c[i], c[(i+1) % n]))) for i in range(n)]
CP = [(c, pairs(c)) for c in cyc]
def build(A, F):
    if len(F) > K: return ('cnt',)
    for v in range(n):
        if sum(1 for p in F if v in p) >= D: return ('deg', v)
    for v in range(n):
        if sum(1 for p in A if v not in p) >= 18: return ('dense', v)
    best = None
    for c, ps in CP:
        if any(p in F for p in ps): continue
        und = [p for p in ps if p not in A]
        if not und: return ('wit', list(c))
        if best is None or len(und) < len(best): best = und
    if best is None: raise Exception('no cycle', A, F)
    fd = [sum(1 for p in F if v in p) for v in range(n)]
    a, b = max(best, key=lambda p: (fd[p[0]] + fd[p[1]], max(fd[p[0]], fd[p[1]])))
    return ('split', a, b, build(A | {(a, b)}, F), build(A, F | {(a, b)}))
def leaves(t): return 1 if t[0] != 'split' else leaves(t[3]) + leaves(t[4])
t = build(frozenset(), frozenset())
print('leaves', leaves(t))
pickle.dump(t, open('/workspace/research/STRC6/k4d10/hamcert/tree8c.pkl', 'wb'))
