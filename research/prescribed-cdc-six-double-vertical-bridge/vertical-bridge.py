#!/usr/bin/env python3
from itertools import product
from pathlib import Path
from collections import Counter
import sys

L=(0,2,1,3)
R=(0,3,1,2)
T=(0,1,3,2)
A=1;B=2;C=3
def xor(t):
    x=0
    for u in t:x^=u
    return x
def raw(g,profile):
    role=[i for i in range(6) if g>>i&1]
    n=len(role)-1
    for t in range(1<<(2*n)):
        if not (profile>>t)&1:continue
        seq=[t>>(2*j)&3 for j in range(n)]
        seq.append(A^xor(seq))
        yield tuple(dict(zip(role,seq)).get(i,0) for i in range(6))
def recode(q,p):return tuple(p[x] for x in q)
def add(x,y):return tuple(a^b for a,b in zip(x,y))
def ell(c):return (c>>1)^(c&1)
def exact_profile(f,g,profile):
    return [(f(q),tuple(q)) for q in raw(g,profile)]
def f_proj(q,x,y):return (ell(q[y]),q[x]>>1)
def h_proj(q,x,y):return (q[y]>>1,ell(q[x]))
def diff_pair(f,h,x,y):
    f0={f_proj(q,x,y) for q in f}
    h0={h_proj(q,x,y) for q in h}
    return {(a^c,b^d) for (a,b),(c,d) in product(f0,h0)}
def native_v(x,p):
    roles=[i for i in range(6) if i!=x]
    for l in range(32):
        if l.bit_count()%2!=1:continue
        q=[0]*6
        for j,j0 in enumerate(roles):
            q[j0]=2*((p>>j0)&1)+((l>>j)&1)
        yield tuple(q)
def physical(t,f,x,p,orientation,comp_perm):
    return {add(recode(a,orientation),recode(b,comp_perm))
            for a,b in product(native_v(x,p),f)}
P={}
for l in Path(sys.argv[1]).read_text().splitlines():
    k,f,*_=l.split()
    P.setdefault(int(k),[]).append(int(f,16))
counts={};controls=0
for y,s in ((1,15),(1,30),(2,15),(2,29),(2,30),(2,60)):
    x=0
    cnt=Counter()
    for f0,h0 in product(P[2],P[4]):
        f=list(raw(3,f0));h=list(raw(s,h0))
        got=diff_pair(f,h,x,y)
        cnt[len(got)]+=1
        if (f0*191+h0)%131!=0:continue
        for p,q in product(range(64),repeat=2):
            if p&1 or q>>y&1 or p.bit_count()%2 or q.bit_count()%2:continue
            if p>15 or q>15:continue
            F=physical(None,f,x,p,L,R)
            H=physical(None,h,y,q,R,L)
            assert bool(F&H)==(((p>>y)&1,q&1) in got),(y,s,f0,h0,p,q,got)
            controls+=1
    counts[y,s]=dict(sorted(cnt.items()))
print('distinct omissions B/C V-anchors projected exact row totals',counts)
print('literal whole physical V-line controls',controls)
