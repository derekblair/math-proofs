#!/usr/bin/env python3
"""Independent exact full pair matrix by forward/backward edge flux."""
from collections import defaultdict
from itertools import product
L,d,k=103,13,9; N=2*L-1;u=L-d;v=L+d
maxs=(N,k,k)
box=list(product(range(N+1),range(k+1),range(k+1)))
def moves(s):
    a,b,c=s
    if a<N and (a+1!=v or c==k):yield 0,(a+1,b,c)
    if b<k and a>=u:yield 1,(a,b+1,c)
    if c<k and a<v:yield 2,(a,b,c+1)
F=defaultdict(int,{(0,0,0):1}); B=defaultdict(int,{maxs:1})
for s in box:
    for i,t in moves(s):F[t]+=F[s]
for s in reversed(box):
    for i,t in moves(s):B[s]+=B[t]
T=F[maxs]
assert T==B[(0,0,0)]==234905028726770229262050460
# Save only the number of later-chain prefixes below each event and
# turn these count histograms into all strict inter-chain precedences.
counts=defaultdict(lambda:defaultdict(int))
for s in box:
    for i,t in moves(s):
        mass=F[s]*B[t]
        if mass:
            for j in range(3):
                if i!=j:counts[i,s[i]+1,j][s[j]]+=mass
V=tuple((i,x) for i in range(3) for x in range(1,maxs[i]+1))
def before(e,f):
    i,a=e;j,b=f
    if i==j:return T*int(a<b)
    return sum(w for p,w in counts[i,a,j].items() if p<b)
D={v:0 for v in V};ties=0
for r,x in enumerate(V):
    for y in V[r+1:]:
        a=before(x,y); b=before(y,x)
        assert a+b==T
        ties+=a==b
        D[x]+=a<b
        D[y]+=a>b
O=tuple(sorted(V,key=D.get))
transitive=not ties and all(D[x]==t for t,x in enumerate(O))
print("strict global majority",transitive,"ties",ties)
assert transitive
for x,y in zip(O,O[1:]):
    assert 2*before(x,y)>T
good=[(x,y,before(x,y)) for x,y in zip(O,O[1:]) if 3*before(x,y)<=2*T]
a,b,c=(1,1),(0,L),(2,k)
print("target locations in majority",O.index(a)+1,O.index(b)+1,O.index(c)+1,"balanced adjacent count",len(good))
print("target pair counts",before(a,b),before(b,c),before(a,c))
assert before(a,b)==before(b,c)==156649336406549555102090375
assert before(a,c)==156521157806275909266847929
if good:print("first adjacent witness",good[0])
