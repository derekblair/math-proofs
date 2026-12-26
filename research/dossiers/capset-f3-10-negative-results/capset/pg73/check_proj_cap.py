#!/usr/bin/env python3
"""Independent checker: a file of vectors over F3 (one per line, digits 0/1/2) is a cap in PG(k-1,3):
all vectors nonzero, pairwise projectively distinct, and no three projective points collinear (no a*u+b*v+c*w=0, abc!=0).
Pure standard library. Usage: check_proj_cap.py file"""
import sys, itertools
V=[tuple(int(c) for c in l.strip()) for l in open(sys.argv[1]) if l.strip()]
k=len(V[0]); assert all(len(v)==k for v in V)
def norm(v):
    for x in v:
        if x: return tuple((x*y)%3 for y in v)   # x in {1,2}, x*x=1 mod 3
    return None
N=[norm(v) for v in V]; assert None not in N, 'zero vector'
P=set(N); assert len(P)==len(N), 'repeated projective point'
bad=0
for u,v in itertools.combinations(N,2):
    for s in (1,2):
        w=norm(tuple((a+s*b)%3 for a,b in zip(u,v)))
        if w in P: bad+=1
print(f"{len(N)} points in PG({k-1},3); collinear triples: {bad//3 if bad else 0}; CAP: {bad==0}")
