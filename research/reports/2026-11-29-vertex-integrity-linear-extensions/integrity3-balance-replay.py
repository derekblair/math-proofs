"""Exact 1/3--2/3 replay for Hasse vertex integrity at most 3."""
from itertools import product
from collections import Counter
from fractions import Fraction

def sub(T):
    for B in product((0,1),repeat=len(T)):
        yield tuple(t for t,b in zip(T,B) if b)

def poset(n,E):
    A=[0]*n
    for a,b in E:A[a]|=1<<b
    for k in range(n):
        for a in range(n):
            if A[a]>>k&1:A[a]|=A[k]
    if any(A[i]>>i&1 for i in range(n)):return None
    # A cover input must have no intermediate on any supplied edge.
    if any(any(A[a]>>w&1 and A[w]>>b&1 for w in range(n)) for a,b in E):return None
    return A

def bits(v):
    while v:
        b=v&-v;v^=b;yield b.bit_length()-1

def find(n,A):
    B=[sum(1<<x for x in range(n) if A[x]>>y&1) for y in range(n)]
    Pairs=[(a,b) for a in range(n) for b in range(a+1,n) if not(A[a]>>b&1 or A[b]>>a&1)]
    if not Pairs:return None,0
    allv=(1<<n)-1
    up=[0]*(1<<n);down=[0]*(1<<n);arcs={}
    up[0]=1;down[allv]=1
    for s in range(1<<n):
        if not up[s]:continue
        ava=tuple(a for a in bits(allv^s) if not B[a]&~s)
        arcs[s]=ava
        for a in ava:up[s|1<<a]+=up[s]
    for s,ava in reversed(arcs.items()):
        if s==allv:continue
        down[s]=sum(down[s|1<<a] for a in ava)
    assert down[0]==up[allv]>0
    total=down[0];best=None
    for a,b in Pairs:
        wins=sum(up[s]*down[s|1<<a] for s,ava in arcs.items() if not s>>b&1 and a in ava)
        h=min(wins,total-wins)
        if best is None or h>best:best=h
    assert 3*best>=total,(n,A,best,total)
    return Fraction(best,total),total

def edgecodes(anchor,x,d):
    return [(anchor,x)] if d==1 else [(x,anchor)] if d==2 else []

def case0():
    T=((1,()),(2,((0,1),)),(3,((0,1),(1,2))),(3,((0,1),(0,2))),(3,((1,0),(2,0))))
    for C in sub(T):
        n=0;E=[]
        for m,H in C:E.extend((a+n,b+n) for a,b in H);n+=m
        yield n,E

def case1():
    T=tuple((1,d,0) for d in range(3))+tuple((2,d,j) for d,j in ((0,0),(1,0),(1,1),(2,0),(2,1)))
    for C in sub(T):
        n=1;E=[]
        for m,d,j in C:
            if m==2:E.append((n,n+1))
            E.extend(edgecodes(0,n+j,d));n+=m
        yield n,E

def case2():
    T=tuple(product(range(3),repeat=2))
    for C in sub(T):
        for anchor_case in range(3):
            E=edgecodes(0,1,anchor_case)
            for x,(d1,d2) in enumerate(C,2):
                E.extend(edgecodes(0,x,d1));E.extend(edgecodes(1,x,d2))
            yield len(C)+2,E
for fn in (case0,case1,case2):
    tried=valid=nonchain=maxn=0;least=Fraction(1)
    for n,E in fn():
        tried+=1
        A=poset(n,E)
        if A is None:continue
        valid+=1;maxn=max(maxn,n)
        b,total=find(n,A)
        if b is not None:
            nonchain+=1;least=min(least,b)
    print(fn.__name__,tried,valid,nonchain,maxn,least)
