#!/usr/bin/env python3
"""Rebuild patch candidates independently of MILP and check components."""
from glob import glob

def build(a,b,D,ends):
    n=a*a+b*b;k=(-a*pow(b,-1,n))%n
    point=lambda i,j:(i+j*k)%n
    p,q=[point(*e) for e in ends]
    R=set(range(n-a,n))
    for i,j in D:
        u,v=point(i,j),point(i,j+1)
        assert u!=v and u not in R and v not in R
        R.update((u,v))
    assert p!=q and p not in R and q not in R
    E=[set() for _ in range(2*n)]
    def add(u,v):E[u].add(v);E[v].add(u)
    for side,d in enumerate((1,k)):
        x=n-1;prev=1
        for _ in range(n):
            want=2 if x in R else 0 if not side and x in (p,q) else 1
            bit=want-prev
            assert bit in (0,1)
            y=(x+d)%n
            if bit:add(side*n+x,side*n+y)
            x=y;prev=bit
        assert prev==1
    for x in range(n):
        if x not in R:add(x,n+x)
    assert all(len(y)==(1 if x in (p,q) else 2) for x,y in enumerate(E))
    return n,k,p,q,E

def classes(E):
    seen=set();ans=[]
    for i in range(len(E)):
        if i in seen:continue
        part=set();stack=[i];seen.add(i)
        while stack:
            u=stack.pop();part.add(u)
            for v in E[u]:
                if v not in seen:seen.add(v);stack.append(v)
        ans.append(part)
    return ans

