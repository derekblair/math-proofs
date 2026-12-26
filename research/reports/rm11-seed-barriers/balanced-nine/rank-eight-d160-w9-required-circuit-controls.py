#!/usr/bin/env python3
from itertools import combinations
from random import Random
from collections import Counter

def rank(points):
    if not points: return -1
    a,*rest=sorted(points)
    sp={0}
    for x in rest:
        if x^a not in sp: sp |= {y^x^a for y in sp}
    return len(sp).bit_length()-1

def independent_planes(S,required):
    for a,b,c,d in combinations(S,4):
        if a^b^c^d==0 and required<={a^b,a^c,a^d}:
            yield frozenset((a,b,c,d))

def driver_planes(S,required):
    if len(required)>=2:
        u,v,*_=sorted(required)
        if not required<={u,v,u^v}: return set()
        return {frozenset((x,x^u,x^v,x^u^v)) for x in S if x==min(x,x^u,x^v,x^u^v)
                and {x,x^u,x^v,x^u^v}<=S}
    return {frozenset((x,y,z,x^y^z)) for x,y,z in combinations(sorted(S),3)
            if x^y^z>z and x^y^z in S and required<={x^y,x^z,y^z}}

def driver(K,S,required,r):
    if len(K)>9 or len(S)<9 or rank(S)<r:return False
    return any(len(K|P)<=9 and rank(K|P)+9-len(K|P)>=r for P in driver_planes(S,required))

def exact(K,S,required,r):
    if len(K)>9 or len(S)<9:return False
    P=list(independent_planes(S,required))
    for xs in combinations(S-K,9-len(K)):
        X=K|set(xs)
        if rank(X)>=r and any(a<=X for a in P):return True
    return False

rng=Random(841513)
counts=Counter()
for i in range(1600):
    j=5+i%3
    u,v=rng.sample(range(1,1<<j),2)
    z=rng.randrange(1<<j)
    P={z,z^u,z^v,z^u^v}
    S=set(rng.sample(range(1<<j),rng.randrange(9,13)))
    if i%3!=0:
        S|=P
        while len(S)>12:S.remove(rng.choice(sorted(S-P)))
    K=set(rng.sample(sorted(S),rng.randrange(3,10)))
    if i%4==0:D=set()
    elif i%4==1:D={u}
    elif i%4==2:D={u,v}
    else:D={u,v,u^v} if i%8==3 else {u,v,rng.randrange(1,1<<j)}
    assert driver_planes(S,D)==set(independent_planes(S,D))
    for r in (0,6):
        b=exact(K,S,D,r)
        assert driver(K,S,D,r)==b,(K,S,D,r)
        counts[(r,b)]+=1
print('exhaustive controls',sum(counts.values()),sorted(counts.items()))

for E in ([9,14,57,119],[57,86,115,124],[15,28,51,83],[23,94,111,113]):
    A=[0,1,2,4,8,16,32,64]+list(E)
    cuts=[]
    for d in range(1,128):
        a=sum((p&d).bit_count()%2 for p in A)
        if min(a,12-a)<=2:cuts.append(d)
    print('extras',E,'small cuts',cuts,'linear span rank',rank([0]+cuts))

for i in range(32):
    T=set(rng.sample(range(256),31))
    z=rng.randrange(1,256)
    lhs=sum(sum(1-2*((d&x).bit_count()%2) for x in T)**2
            for d in range(256) if (d&z).bit_count()%2)
    assert lhs==128*(31-sum((x^z) in T for x in T))
print('signed half-Parseval controls',32)

A=[0,1,2,4,8,16,32,64,23,94,111,113]
sign=[1]*8+[-1,-1,1,-1]
T={x for x in range(128) if sum(s*(1-2*((x&d).bit_count()%2)) for s,d in zip(sign,A))%3}
P=driver_planes(T,{6,126})
assert sorted(map(min,P))==[9,17,18,19,34,41,42,43,59]
assert all(rank(X|Y)<=3 for X,Y in combinations(P,2))
print('nine admissible plane representatives', sorted(map(min,P)), 'all parallel-pair spans <=3')
