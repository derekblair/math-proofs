#!/usr/bin/env python3
"""Materialized cheap completion, for normalization only (contains C8)."""
from pathlib import Path
from collections import deque
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
with redirect_stdout(StringIO()):
    import verify as V

# Heawood graph (Fano point-line Levi graph), with vertex 0 removed.
X=[set() for _ in range(14)]
for i in range(7):
    for j in range(7):
        if (i-j)%7 in {0,1,3}:
            X[i].add(7+j); X[7+j].add(i)
assert all(len(S)==3 for S in X)
assert all(V.connected(X,deleted) for deleted in combinations(range(14),2))
ports=sorted(X[0])
triples=[list(map(int,L.split())) for L in
         (Path(__file__).parent/'triples.txt').read_text().splitlines()]
B=[S.copy() for S in V.F]
for I in triples:
    off=len(B)-1
    B.extend(set() for _ in range(13))
    for v in range(1,14):
        B[off+v].update(off+u for u in X[v] if u)
    for y,p in zip(I,ports,strict=True):
        assert y not in B[off+p]
        B[y].add(off+p);B[off+p].add(y)
assert len(B)==2239
assert all((len(S)==2 if i in (V.c,V.z,V.w) else len(S)==3)
           for i,S in enumerate(B))
col=V.color(B)
assert col[V.c]==col[V.z]==col[V.w]!=col[V.a]==col[V.t]
R=V.avoid(B,V.c)
H=V.augment(R,V.z,V.w)
J=V.augment(R,V.a,V.t)
for G,low,e in [(H,{V.a,V.t},{V.z,V.w}),(J,{V.z,V.w},{V.a,V.t})]:
    assert V.connected(G)
    assert {i for i,S in enumerate(G) if len(S)==2}==low
    assert all(len(S)==3 for i,S in enumerate(G) if i not in low|{V.c})
    assert {frozenset((i,j)) for i,S in enumerate(G) for j in S if col[i]==col[j]}=={frozenset(e)}
    assert all(V.connected(G,[v]) for v in e)
# C4-free normalization check; the cheap patch deliberately has C8,
# which validates that this materialization is not the large-prefix witness.
for i,S in enumerate(B):
    seen=set()
    for j in S:
        others=B[j]-{i}
        assert not seen&others
        seen.update(others)
M=V.avoid(X,0)
def eight(P):
    if len(P)==8:return P if P[0] in M[P[-1]] else None
    return next((Q for v in M[P[-1]]-set(P) if (Q:=eight(P+[v]))),None)
C8=next(Q for j in range(1,14) if (Q:=eight([j])))
print("literal 2,239-vertex materialized control: normalized B, both unique-edge OCT1 poles, C4-free")
print("cheap patch C8",C8,"(normalization-only control, not a finite-prefix witness)")
