#!/usr/bin/env python3
from itertools import combinations
P=(((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)))
E=tuple(combinations(range(4),2))
def system(k):
    columns={}
    for t in range(2):
        for q in range(3):
            for a in range(1<<k):
                columns[t,q,a]=len(columns)
    eq=[]
    def check(v,c):
        for x,y in combinations(range(c),2):
            m=0
            for i,side in v:
                if side[x]==side[y]:m|=1<<i
            eq.append((m,0))
    v=[]
    for q in range(3):
        for a in range(1<<k):
            v.append((columns[0,q,a],tuple(int(i in P[q][0]) for i in range(4))
                                       +tuple((a>>i)&1 for i in range(k))))
    check(v,4+k)
    for q in range(3):
        v=[]
        for a in range(1<<k):
            z=tuple((a>>i)&1 for i in range(k))
            v.append((columns[0,q,a],(1,0)+z))
            for h in range(3):
                if h!=q:v.append((columns[1,h,a],(1,1)+z))
        check(v,2+k)
    eq.append((1<<columns[0,0,(1<<k)-1],1))
    return columns,eq
def solve(eq,n):
    b={}
    for m,v in eq:
        while m:
            j=(m&-m).bit_length()-1
            if j not in b:
                b[j]=(m,v);break
            u,c=b[j];m^=u;v^=c
        if not m and v:return None
    value=0
    for j,(m,v) in sorted(b.items(),reverse=True):
        if ((m&value).bit_count()^v)&1:value|=1<<j
    return value
def support(k,idx,x):
    s=0
    for q in range(3):
        if x>>idx[0,q,(1<<k)-1]&1:s|=1<<E.index(P[q][0])
        if x>>idx[0,q,0]&1:s|=1<<E.index(P[q][1])
        if x>>idx[1,q,(1<<k)-1]&1:s|=1<<(6+q)
    return s
def last(k,idx,s):
    out=[]
    for q in range(3):
        for z in (0,1):
            i=E.index(P[q][z])
            if i and s>>i&1:out.append((1<<idx[0,q,0 if z else (1<<k)-1],0))
        if any(h!=q and s>>(6+h)&1 for h in range(3)):
            out.append((1<<idx[1,q,(1<<k)-1],0))
    return out
i1,e1=system(1);i2,e2=system(2)
patterns={}
for a in range(1<<len(i1)):
    if all((m&a).bit_count()%2==b for m,b in e1):
        s=support(1,i1,a)
        patterns[s]=a
print("parity one-mark supports",len(patterns),sorted(patterns))
bad=[]
for s,a in sorted(patterns.items()):
    b=solve(e2+last(2,i2,s),len(i2))
    if b is not None:
        assert all((m&b).bit_count()%2==v for m,v in e2+last(2,i2,s))
        bad.append((s,support(2,i2,b)))
print("parity-alone compatibility survivors",bad)
