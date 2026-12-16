#!/usr/bin/env python3
from pathlib import Path
from itertools import product
import sys

book=[[]]+[[(x,y)] for x in range(5) for y in range(5) if abs(x-y)<=1]
book += [[(i,i+1),(i+1,i)] for i in range(4)]
index={frozenset(row):i for i,row in enumerate(book)}
def cap(rows):
    rows=set(rows)
    keep=frozenset(p for p in rows if not any(p!=q and p[0]<=q[0] and p[1]<=q[1] for q in rows))
    return index[keep]
def xy(s,r):
    a,b=s;c,d=r
    return min(4,a+c,1+b+d),min(4,b+d,1+a+c)
L=(0,2,1,3); R=(0,3,1,2); tau=(0,1,3,2)
def placed(f, s, p):
    roles=[j for j in range(6) if (s>>j)&1]
    out=[]
    for r in range(1<<(2*(len(roles)-1))):
        if not (f>>r)&1:continue
        v=[(r>>(2*i))&3 for i in range(len(roles)-1)]
        last=1
        for c in v:last^=c
        v.append(last)
        z=[0]*6
        for j,c in zip(roles,v):z[j]=p[c]
        out.append(tuple(z))
    return out
def bcode(v):
    return sum(v[j]<<(2*j) for j in range(5))
def fpoint(q):
    p,v=divmod(q,16)
    v0=[2*((p>>j)&1)+((v>>j)&1) for j in range(4)]
    return tuple([0]+[R[x] for x in v0]+[R[1^v0[0]^v0[1]^v0[2]^v0[3]]])
def parsub(s,m):
    return sum(((m>>j)&1)<<i for i,j in enumerate(k for k in range(6) if (s>>k)&1))
def mwords(indices,n):
    a=[0]*n
    for z in indices:a[z//64]|=1<<(z%64)
    return a
D={}
for line in Path(sys.argv[1]).read_text().splitlines():
    k,f,*x=line.split()
    D[int(k),int(f,16)]=list(map(int,x))
Z=0; counts={k:0 for k in (505,506,947,1261,1262,1276,1451,1465,3151,3166,3215,3229)}
for line in Path(sys.argv[2]).read_text().splitlines():
    x=list(map(lambda y:int(y,16),line.split()))
    assert len(x)==87,len(x)
    v,g,r,t=x[:4]
    s,other=divmod(v,64)
    Rr=placed(r,s,L); Rt=placed(t,other,R)
    Q=set()
    for a,b in product(Rr,Rt):
        z=tuple(i^j for i,j in zip(a,b))
        Q.add(z); Q.add(tuple(tau[y] for y in z))
    assert mwords((bcode(z) for z in Q),16)==x[4:20]
    cuts=[]
    for m in range(1,32):
        cuts.append(cap(xy(a,b) for a,b in product(book[D[3,r][parsub(s,m)]],book[D[4,t][parsub(other,m)]])))
    assert cuts==x[20:51] and D[4,g]==x[51:67]
    left=placed(g,15,L)
    bad=[]
    for q in range(256):
        T0=fpoint(q); T1=fpoint(q^(q>>4))
        if not any(tuple(s^t for s,t in zip(a,v)) in Q for a,v in product(left,(T0,T1))):bad.append(q)
    assert mwords(bad,4)==x[67:71]
    demands=[]
    for m in range(16):
        allowed=[]
        for p,q in (r[0] for r in book[1:14]):
            good=True
            for x0 in (0,1):
                j=2*m+x0
                if not j:continue
                good &= any(u+c>=4 and v+d>=4
                            for u,v in (xy((p,q),a) for a in book[D[4,g][j&15]])
                            for c,d in book[cuts[j-1]])
            if good:allowed.append((4-p,4-q))
        demands.append(cap(allowed))
    assert demands==x[71:]
    counts[v]+=1
print("independent full-color, paired-cut, target and demand controls",sum(counts.values()),sorted(counts.items()))
