#!/usr/bin/env python3
from itertools import product
from collections import Counter
from dirty import count_small, closed, L, R
import sys
def points(f,k):
    r=k-1
    A=[]
    for j in range(1<<(2*r)):
        if f>>j&1:
            p,v=divmod(j,1<<r)
            p|=(p.bit_count()&1)<<r
            v|=(1^(v.bit_count()&1))<<r
            A.append(tuple(2*((p>>i)&1)+((v>>i)&1) for i in range(k)))
    return A
def shape(F,m,n):
    a={};b={}
    for x in F:
        u=tuple(L[z] for i,z in enumerate(x) if i not in (m,n))
        v=tuple(R[z] for i,z in enumerate(x) if i not in (m,n))
        a[u]=a.get(u,0)|(1<<L[x[m]])
        b[v]=b.get(v,0)|(1<<R[x[m]])
    assert sum(x.bit_count() for x in a.values())==len(F)==sum(x.bit_count() for x in b.values())
    return tuple(sorted(Counter((a.get(u,0),b.get(u,0)) for u in a.keys()|b.keys()).items()))
SUM=[[0]*16 for _ in range(16)]
for a,b in product(range(16),repeat=2):
    SUM[a][b]=sum(1<<c for c in {i^j for i in range(4) for j in range(4) if a>>i&1 and b>>j&1})
def mixed(A,s,t):
    return sum(k*(SUM[u][t]|SUM[v][s]).bit_count() for (u,v),k in A)
D=[]
for F in count_small(3):
    if any(not any(x[i] for x in F)for i in range(3)) or 2 in closed(F): continue
    A=shape(F,0,1)
    assert all(mixed(A,s,t)>=2*(s.bit_count()+t.bit_count())
               for s,t in product(range(16),repeat=2))
    D.append(A)
D=set(D)
print("all support3 pointed exclusive-dirty raw spectra",len(D),"pass the coefficient >=2 gate")
E={};qual=0
for l in open(sys.argv[1]):
    q=l.split()
    if int(q[0])!=31: continue
    F=points(sum(int(x,16)<<(64*i) for i,x in enumerate(q[3:])),5)
    S=closed(F)
    assert len(S)>=2
    if len(S)!=2:continue
    qual+=1
    a,b=sorted(S)
    for u,v in ((a,b),(b,a)):
        sp=shape(F,u,v)
        E.setdefault(sp,(F,u,v))
if E:
    q=min((sum(k*mixed(A,s,t) for (s,t),k in B),A,B) for A,B in product(D,E))
    print("support5 width<=64 exactly-three-dirty orbits",qual,"pointed spectra",len(E),"spectrum comparisons",len(D)*len(E),"min exact",q[0])
else: print("support5 width<=64 has no three-dirty full supports")
