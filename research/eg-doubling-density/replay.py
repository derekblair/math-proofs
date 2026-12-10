#!/usr/bin/env python3
"""Exact ordered-degeneracy search with midpoint C8 oracle and strip control."""
from collections import deque
from itertools import combinations

def indices(m):
    while m:
        t=m&-m;m^=t
        yield t.bit_length()-1

def exclusion(n=11,budget=6,quotient=False):
    visits=[0]*(n+1)
    def search(A,defect):
        j=len(A)
        visits[j]+=1
        if j==n:return A
        def halves(a,b):
            for s in indices(A[a] & ~(1<<b)):
                for t in indices(A[s] & ~((1<<a)|(1<<b))):
                    for m in indices(A[t] & ~((1<<a)|(1<<b)|(1<<s))):
                        yield m,(1<<s)|(1<<t)
        def forbidden(a,b):
            if A[a]&A[b]:return True
            if j<7:return False
            first={}
            for m,U in halves(a,b):first.setdefault(m,[]).append(U)
            return any(not U&V for m,V in halves(b,a) for U in first.get(m,()))
        def attach(key,newdef):
            if quotient and j and key>>(j-1)==0 and key<A[-1]:return None
            return search(tuple(v|(((key>>i)&1)<<j) for i,v in enumerate(A))+(key,),newdef)
        for a,b in combinations(range(j),2):
            key=(1<<a)|(1<<b)
            if quotient and j and key>>(j-1)==0 and key<A[-1]:continue
            if not forbidden(a,b):
                ans=attach(key,defect)
                if ans is not None:return ans
        if defect+1<=budget:
            for a in range(j):
                ans=attach(1<<a,defect+1)
                if ans is not None:return ans
        if defect+2<=budget:return attach(0,defect+2)
        return None
    return search((),0),visits

def strip(p=11,cutoff=8):
    def mul(x,y):
        a,b,c,d=x;e,f,g,h=y
        return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
    I=(1,0,0,1)
    G=((1,2,0,1),(1,-2,0,1),(1,0,2,1),(1,0,-2,1))
    states=[(I,-1)]; count=0
    for k in range(1,cutoff+1):
        states=[(mul(x,y),i) for x,prev in states for i,y in enumerate(G) if (i^1)!=prev]
        assert all(x!=I for x,i in states)
        count+=len(states)
    seen={I}; todo=deque([I])
    while todo:
        x=todo.popleft()
        for g in (G[0],G[2]):
            y=mul(x,g)
            if y not in seen:
                seen.add(y);todo.append(y)
    assert len(seen)==p*(p*p-1)
    return count,len(seen)

if __name__=='__main__':
    import sys
    print('strip control:',strip(),flush=True)
    if len(sys.argv)>1:
        result,counts=exclusion(int(sys.argv[1]),int(sys.argv[2]),True)
        print('exhausted' if result is None else 'witness',counts)
        if result is not None:print(result)

def check_witnesses(path):
    import json
    from pathlib import Path
    expected={8:(6,5),10:(9,6),13:(11,7),15:(14,8),21:(16,9)}
    for order,item in json.loads(Path(path).read_text()).items():
        n=int(order)
        start,defect=expected[n]
        A=[set() for _ in range(n)]
        running=0
        for j,P in enumerate(item['parents']):
            assert len(P)==len(set(P))<=2 and all(0<=p<j for p in P)
            for p in P:A[p].add(j);A[j].add(p)
            running+=2-len(P)
            if j+1>=start:assert running==defect
        assert n==len(item['parents']) and running==defect==item['deficit']
        def bad(start,v,k,seen):
            if k==1:return start in A[v]
            return any(bad(start,w,k-1,seen|{w}) for w in A[v]-seen)
        assert not any(bad(v,v,k,{v}) for v in range(n) for k in (4,8))
    print('five literal graphs checked; sharp witnesses for h=6..21')

if __name__=='__main__':
    from pathlib import Path
    check_witnesses(Path(__file__).with_name('witnesses.json'))
