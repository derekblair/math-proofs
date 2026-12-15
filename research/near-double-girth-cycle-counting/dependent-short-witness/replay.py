from collections import Counter
from itertools import combinations, permutations
from importlib.machinery import SourceFileLoader
from pathlib import Path

base = Path(__file__).resolve().parent.parent / 'mixed-fingerprint-rooted-trace'
core = SourceFileLoader('mixed_core', str(base / 'core.py')).load_module()

def members(n, E, s):
    A = [set() for _ in range(n)]
    for u, v in E:
        A[u].add(v)
        A[v].add(u)

    def ball(start, depth, u, v):
        found = {start}
        front = {start}
        for _ in range(depth):
            nxt = {y for x in front for y in A[x] if
                   not ((x == u and y == v) or (x == v and y == u))} - found
            found |= nxt
            front = nxt
        return found

    return {e for e in E if ball(e[0], (s-1)//2, *e) & ball(e[1], s//2, *e)}

def cycle_sets(n, h):
    return {frozenset(core.canon(zip(w, w[1:]+w[:1]))) for w in permutations(range(n),h)}

all_edges = list(combinations(range(5),2))
C = {h: cycle_sets(5,h) for h in range(3,6)}
count = 0
for i in range(1<<len(all_edges)):
    E = {e for j,e in enumerate(all_edges) if ((i>>j)&1)}
    U = set()
    for s in range(3,6):
        for c in C[s]:
            if c <= E: U.update(c)
        assert members(5,E,s) == U
        count += 1
assert count == 3072

X = core.canon(core.ring(8))
I = {(0,2),(0,3)}
for removed in (set(),{(5,6)}):
    G = (X-removed)|I
    assert (0,3) not in members(8,G-{(0,2)},3)
    U = members(8,G,3)
    anchor = {(0,1),(1,2),(0,2)}
    assert anchor <= U and I <= U
    restorations = {
        frozenset(A)
        for e in anchor for f in U-{e}
        for A in core.completions(8,G-{e,f},len(removed),'delete')
    }
    assert frozenset(X) in restorations
    profiles = []
    for A in sorted(restorations,key=lambda z:sorted(z)):
        y, actual = core.check(8,G,A,None,5)
        if A == X: assert y == actual
        profiles.append(y)
    for u in range(8):
        if any(y[u] != profiles[0][u] for y in profiles):
            profiles = [y for y in profiles if y[u] == actual[u]]
    assert profiles and all(y == actual for y in profiles)
    print('PASS dependent witness with',len(removed),'deletions;',len(restorations),'completions')
print('PASS',count,'exhaustive graph/threshold edge-membership comparisons')
