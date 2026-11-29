#!/usr/bin/env python3
"""Negative canonical-pin correlation in an actual mixed tau=3 split."""
from functools import lru_cache
from itertools import product,combinations
from fractions import Fraction
n=67;T=tuple(range(6))
D0=tuple(range(6,31));D01=tuple(range(31,36));D02=(36,);D12=(37,)
U45=tuple(range(38,46));U5=tuple(range(46,66));U3=(66,)
D=D0+D01+D02+D12;U=U45+U5+U3
types=((D0,{0}),(D01,{0,1}),(D02,{0,2}),(D12,{1,2}),(U45,{4,5}),(U5,{5}),(U3,{3}))
omit={x:S for group,S in types for x in group}
p=[0]*n
def add(x,y):p[y]|=1<<x
for path in (D0+D01,U45+U5):
    for i,j in zip(path,path[1:]):add(i,j)
for x,y in product(D,U):add(x,y)
for d,t in product(D,T):
    if t not in omit[d]:add(d,t)
for u,t in product(U,T):
    if t not in omit[u]:add(t,u)
c=p[:]
for k in range(n):
    for y in range(n):
        if c[y]>>k&1:c[y]|=c[k]
assert all(not(c[i]>>i&1) for i in range(n))
assert all(not(c[j]>>i&1) for i,j in product(T,T))
assert all(omit[x]=={i for i in T if not(c[x]>>i&1 or c[i]>>x&1)} for x in D+U)
H=set()
for G in (D,U):
    for a,b in combinations(set(frozenset(omit[x]) for x in G),2):
        if a&b:H|={w for w in (a,b) if len(w)==2}
assert H=={frozenset(x) for x in ((0,1),(0,2),(1,2),(4,5))}
def ext(q):
    @lru_cache(None)
    def rec(I):
        if I==(1<<n)-1:return 1
        return sum(rec(I|1<<i) for i,r in enumerate(q) if not(I>>i&1) and not(r&~I))
    return rec(0)
def pins(mask):
    q=p[:]
    if mask&1:
        for x in D:q[2]|=1<<x
    if mask&2:
        for x in U:q[x]|=1<<3
    return ext(q)
Z,A,B,J=[pins(i) for i in range(4)]
assert (Z,A,B,J)==(1761896286,1751391264,1760847156,1750348056)
counts=[]
for i,j in combinations(T,2):
    if i//3!=j//3:continue
    q=p[:];q[j]|=1<<i
    counts.append(ext(q))
assert counts==[1356070518,1581990192,1374028542,1476580398,1586739048,1237777833]
assert all(3*c>2*Z for c in counts)
cov=Fraction(J*Z-A*B,Z*Z)
assert cov==Fraction(-5436888196,28743319653894387)<0
cross=p[:];cross[3]|=1<<2
fcross=ext(cross)
assert Fraction(2*fcross-Z,Z)==Fraction(Z-J,Z)
print('tau=3, total',Z,'internal counts',counts,'both pins',Z-A-B+J,
      'canonical pin covariance',cov,'central comparison',Fraction(fcross,Z))
