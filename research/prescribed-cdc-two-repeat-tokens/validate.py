#!/usr/bin/env python3
import ast
from collections import Counter
from functools import lru_cache
import sys
L=(0,2,1,3);R=(0,3,1,2)
@lru_cache(None)
def tree_profile(t):
    if isinstance(t,int):return frozenset({tuple(int(i==t) for i in range(6))})
    X,Y=map(tree_profile,t)
    return frozenset(tuple(a[x]^b[y] for x,y in zip(u,v))
                   for a,b in ((L,R),(R,L)) for u in X for v in Y)

def leaves(t):
    if isinstance(t,int):return [t]
    return leaves(t[0])+leaves(t[1])

def ix(z):
    p=sum((x>>1&1)<<i for i,x in enumerate(z[:5]))
    v=sum((x&1)<<i for i,x in enumerate(z[:5]))
    return p*32+v

def load(f):return sum(1<<ix(x) for x in f)

count=0
for l in open(sys.argv[1]):
    q=l.split();S,n,k=map(int,q[:3]);t=ast.literal_eval(q[-1])
    assert len(q)==20
    count+=1
    U=tree_profile(t)
    assert n==len(U) and load(U)==sum(int(x,16)<<(64*i) for i,x in enumerate(q[3:19]))
    C=Counter(leaves(t))
    assert all(0<=i<6 for i in C) and all(c==1 for i,c in C.items() if i>1)
    assert S==sum(1<<i for i in C)
assert count==692

T=(4,((1,(0,(2,3))),(0,5)))
F=tree_profile(T)
assert len(F)==60 and set(leaves(T))==set(range(6))
assert all(any(tuple(x^(p if i in (a,b) else 0) for i,x in enumerate(z)) not in F
              for p in (1,2) for z in F)
           for a in range(6) for b in range(a+1,6))
print("all 692 real token witnesses and the separate 60-load physical gap verified")
