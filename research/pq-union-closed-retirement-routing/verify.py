#!/usr/bin/env python3
from itertools import combinations, product
from random import Random
from functools import lru_cache
from pathlib import Path
from collections import defaultdict
import hashlib

def sub(a,b): return a&b==a

def h_edges(masks):
    return {(a,b) for a in masks for b in masks if a!=b and sub(a,b) and
            not any(c!=a and c!=b and sub(a,c) and sub(c,b) for c in masks)}

def formula(support, g, r):
    full=(1<<g)-1
    L={0}
    for z in support: L.update({z|v for v in L})
    he=h_edges(L)
    assert full in L
    A=[dict.fromkeys(L,1)]
    B=[dict.fromkeys(L,1)]
    for _ in range(r):
        A.append({y:sum(A[-1][z] for z in L if sub(y,z)) for y in L})
        B.append({y:sum(B[-1][z] for z in L if sub(z,y)) for y in L})
    return A[r][0]-1, sum(A[k][y]*B[r-1-k][x] for x,y in he for k in range(r))-sum(y==full for x,y in he)

def literal(support,g,r):
    F=set()
    for history in product(range(r+1), repeat=len(support)):
        F.add(tuple(max([0]+[c for c,z in zip(history,support) if z>>k&1]) for k in range(g)))
    F.remove((r,)*g)
    def below(x,y): return x!=y and all(a<=b for a,b in zip(x,y))
    v=len(F)
    e=sum(not any(below(x,z) and below(z,y) for z in F) for x in F for y in F if below(x,y))
    return v,e

n=0
for g in range(1,5):
    roots=range(1,1<<g)
    for l in range(1,min(5,len(roots))+1):
        for S in combinations(roots,l):
            top=0
            for z in S:top |= z
            if top!=(1<<g)-1:continue
            for r in (1,2):
                assert literal(S,g,r)==formula(S,g,r)
                n+=1
rng=Random(81834892)
for j in range(150):
    g=5;r=rng.randrange(1,4)
    S=list(set(rng.randrange(1,32) for _ in range(5)))
    missing=31
    for z in S: missing&=~z
    if missing:S.append(missing)
    assert literal(S,g,r)==formula(S,g,r)
    n+=1

# All union-closed families on 4 slots including empty/top; construct augmented paths
# w/ arbitrary repeated aliases (random aggregate helper reuse). Check branch contractions.
minor_cases=0
for g in range(1,5):
    full=(1<<g)-1
    for f in range(1<<max(0,full-1)):
        family={0,full}|{z for z in range(1,full) if f>>(z-1)&1}
        if any(x|y not in family for x in family for y in family):continue
        F=family-{full}
        interior={z:0 for z in range(full)}
        for z in interior:
            for x in F:
                if sub(x,z): interior[z]|=x
            assert interior[z] in F
        HE=h_edges(F)
        routes={}
        for x,y in HE:
            Z=x
            route=[(x,0)]
            additions=[1<<i for i in range(g) if (y^x)>>i&1]
            rng.shuffle(additions)
            for b in additions:
                if rng.randrange(2):route.append((Z,1+rng.randrange(3)))
                Z|=b
                route.append((Z,1+rng.randrange(3)))
            route.append((y,0))
            assert all(sub(a[0],b[0]) for a,b in zip(route,route[1:]))
            routes[x,y]=route
        branch={x:{(x,0)} for x in F}
        freegraph=defaultdict(set)
        crossing=set()
        for (x,y),R in routes.items():
            for v in R:
                j=interior[v[0]]
                assert j in (x,y);branch[j].add(v)
            C=0
            for u,v in zip(R,R[1:]):
                freegraph[u].add(v);freegraph[v].add(u)
                J,K=interior[u[0]],interior[v[0]]
                if J!=K:C+=1;crossing.add((J,K))
            assert C==1
        assert crossing==HE
        assert len(set().union(*branch.values()))==sum(map(len,branch.values()))
        for x,B in branch.items():
            found={(x,0)}
            while True:
                new=found|({z for w in found for z in freegraph[w]}&B)
                if new==found:break
                found=new
            assert B==found
        minor_cases+=1

# Cold direct numerical recheck for every size <= 6 (342? fixture outputs exact).
S=[z for z in range(4095,0,-1) if z.bit_count()==6][:512]
rows={}; choices={}
for line in Path("count.out").read_text().splitlines():
    w=line.split()
    if w[0]=="block":rows[int(w[1])]=tuple(map(int,w[2:]))
    else:choices[int(w[1])]=int(w[3])
assert len(rows)==4095 and len(choices)==12
cold=0
for b,(v,e,w) in rows.items():
    if b.bit_count()>6:continue
    J=[1<<i for i in range(12) if b>>i&1]
    P={sum((1<<i) for i,j in enumerate(J) if z&j) for z in S}
    P.discard(0)
    x,y=formula(P,len(J),31)
    assert (x,y,y-x+1)==(v,e,w)
    cold+=1

# Enumerate each full set partition independently (Bell number B_12).
best=[None]*13; partitions=0
def rec(i, blocks):
    global partitions
    if i==12:
        partitions+=1
        k=len(blocks);w=sum(rows[z][2] for z in blocks)
        if best[k] is None or w<best[k]:best[k]=w
        return
    a=1<<i
    for j,b in enumerate(blocks):
        blocks[j]|=a; rec(i+1,blocks); blocks[j]=b
    blocks.append(a);rec(i+1,blocks);blocks.pop()
rec(0,[])
assert best[1:]==[choices[j] for j in range(1,13)]
print("Literal progress instances:",n)
print("Union-closed augmented-routing controls:",minor_cases)
print("Independently counted fixture blocks:",cold)
print("Enumerated exact layouts:",partitions)
print("Fixture output SHA256:",hashlib.sha256(Path('count.out').read_bytes()).hexdigest())
