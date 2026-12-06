#!/usr/bin/env python3
from itertools import combinations
from collections import Counter
from math import factorial
from pathlib import Path
import sys

def prefix(r,t):
    n=sum(r); q=(n-1)//3
    todo=[(i,x) for i,x in enumerate(r) if x]
    h=[[0,0,0] for _ in range(3)]
    def rec(i):
        if i==len(todo):
            return all(q+1-t[a]<=x<=q+t[a] for a,H in enumerate(h) for x in H)
        l,x=todo[i]; sig=(0,l//3,l%3)
        for p in range(3):
            cells=[(a,(p+k-shift)%3) for a,shift in enumerate(sig) for k in range(x)]
            for a,b in cells: h[a][b]+=1
            good=all(max(H)<=q+t[a] for a,H in enumerate(h)) and rec(i+1)
            for a,b in cells: h[a][b]-=1
            if good: return True
        return False
    return rec(0)

def shapes(n,k=9,lo=1):
    if not n: yield (); return
    if not k: return
    for s in range(lo,n+1):
        for q in shapes(n-s,k-1,s): yield (s,)+q

def folds(slots):
    if not slots: yield (); return
    a,*rest=slots
    for b,c in combinations(rest,2):
        for f in folds([x for x in rest if x not in {b,c}]):
            yield ((a,b,c),)+f

def merge(q,groups):
    removed={i for g in groups for i in g}
    return tuple(sorted([x for i,x in enumerate(q) if i not in removed]+[sum(q[i] for i in g) for g in groups]))

def mass(q):
    return factorial(9)//factorial(9-len(q))//__import__('math').prod(factorial(k) for k in Counter(q).values())

bad3=[]
nres=0
for ix in range(3**9):
    r=tuple(ix//3**i%3 for i in range(9))
    if sum(r)%3!=1:continue
    nres+=1
    assert prefix(r,(1,1,2))
    if not prefix(r,(1,1,1)):
        assert sum(r)==4
        bad3.append(ix)
assert nres==6561 and bad3==[60,180,488,828,900,1476,1548,1620,2432,2674,4376,4618,4860,6594,6618,13128,13152,13176]
print("residues", nres, "exceptional rank-(1,1,1)",bad3)

safe=set()
seen=0
for row in Path(sys.argv[1]).read_text().splitlines():
    ok,pool,bound,k,*q=map(int,row.split())
    if ok:
        assert bound<pool and k==len(q)
        seen+=1
        safe.add(tuple(q))
assert seen==len(safe)==491
for row in Path(sys.argv[2]).read_text().splitlines():
    z,pool,bound,labels=row.split()
    q=tuple(map(int,z.split(',')))
    assert int(bound)<int(pool) and mass(q)==int(labels) and q not in safe
    safe.add(q)
assert len(safe)==626
fiber=[]
for f in folds(list(range(9))):
    hs=[0]*9
    for i,g in enumerate(f):
        for j in g: hs[j]=i
    fiber.append(hs)
assert len(fiber)==280 and len({tuple(x) for x in fiber})==280

rows=list(shapes(34))
cnt=[0]*4
total=[0]*4
for q in rows:
    if q in safe: tag=0
    else:
        A=[i for i,x in enumerate(q) if x==1]
        B=[i for i,x in enumerate(q) if x%3==2]
        R=sum(x%3 for x in q)
        if A and any(merge(q,[(A[0],b)]) in safe for b in B): tag=1
        else:
            pairs=[(a,b,x,y) for a,b in combinations(A,2) for x,y in combinations(B,2) if merge(q,[(a,x),(b,y)]) in safe] if R!=10 else []
            if pairs and all(any(f[a] in (f[x],f[y]) or f[b] in (f[x],f[y]) for a,b,x,y in pairs) for f in fiber): tag=2
            else:
                single2=[(a,b) for a,x in enumerate(q) if x==2 for b,y in enumerate(q) if y%3==1 and merge(q,[(a,b)]) in safe]
                triple1=[(a,b,c) for a,b,c in combinations(A,3) if merge(q,[(a,b,c)]) in safe]
                if (single2 or triple1) and all(any(f[a]==f[b] for a,b in single2) or any(len({f[a],f[b],f[c]})<=(1 if R==7 else 2) for a,b,c in triple1) for f in fiber): tag=3
                else: continue
    print("known",tag,*q)
    cnt[tag]+=1
    total[tag]+=mass(q)
assert len(rows)==5708 and sum(map(mass,rows))==118030185
assert cnt==[626,676,16,105] and total==[23267961,24598980,107100,755118]
print("shapes",len(rows),cnt,"labelled",total,"combined",sum(total))
