#!/usr/bin/env python3
"""Full-affine-rank supports at sizes 9 and 10; exact necessary moment screen."""
from itertools import combinations,product
from functools import lru_cache
import sys
P={12,-4,-20,-36}
def chi(x,y):return 1-2*((x&y).bit_count()&1)
def H(a):
    a=list(a)
    for b in (1,2,4,8,16,32,64):
        for x in range(128):
            if not x&b:a[x],a[x|b]=a[x]+a[x|b],a[x]-a[x|b]
    return a
def degree(a):
    a=list(a)
    for b in (1,2,4,8,16,32,64):
        for x in range(128):
            if x&b:a[x]^=a[x^b]
    return max((x.bit_count() for x,v in enumerate(a) if v),default=0)
def build(s):
    d=s-8; basis=(0,1,2,4,8,16,32,64)
    gl=[(0,1)] if d==1 else [(0,a,b,a^b) for a in range(1,4) for b in range(1,4) if a!=b]
    bank={}
    for E in combinations([x for x in range(128) if x not in basis],d):
        colors=[sum((not(e.bit_count()&1))<<j for j,e in enumerate(E))]
        colors += [sum((e>>i&1)<<j for j,e in enumerate(E)) for i in range(7)]
        colors += [1<<i for i in range(d)]
        for S in product((-1,1),repeat=d):
            sg=sum((x<0)<<j for j,x in enumerate(S))
            choices=[]
            for G in gl:
                im=[G[c] for c in colors]
                choices.append((tuple(im.count(i) for i in range(1<<d))+(G[sg],),tuple(sorted(range(s),key=lambda i:im[i]))))
            key,perm=min(choices)
            pts=basis+E; sig=(1,)*8+S
            if key not in bank:
                bank[key]=(E,S,pts,sig,perm);continue
            _,__,V,U,order=bank[key]
            image=dict(zip(perm,order));t=V[image[0]]
            L=[V[image[j+1]]^t for j in range(7)]
            span={0}
            for x in L:
                assert x not in span
                span|={a^x for a in span}
            gs=sig[0]*U[image[0]]
            scal=[sig[j+1]*U[image[j+1]]*gs for j in range(7)]
            for i,x in enumerate(pts):
                y=t; g=gs
                for j in range(7):
                    if x>>j&1:y^=L[j];g*=scal[j]
                assert y==V[image[i]] and g*sig[i]==U[image[i]]
    return bank
def moment(k,opts,a0):
    # t has parity k. Use nonnegative scaled energy and signed sum.
    odd=k%2;scale=8 if odd else 4;target=128*(k-odd)//scale
    reach={0:1<<(128*k)}
    for v in sorted(opts,key=len):
        nxt={}
        for e,b in reach.items():
            for t in v:
                E=e+(t*t-odd)//scale
                if E<=target:nxt[E]=nxt.get(E,0)|(b<<t if t>=0 else b>>-t)
        reach=nxt
        if not reach:return False
    b=reach.get(target,0)
    allowed=(0,a0) if a0 else (-1,0,1)
    return any(b>>(128*k+128*f)&1 for f in allowed)
def screen(s):
    bank=build(s)
    print(f's={s} signed affine classes={len(bank)}',file=sys.stderr)
    for key,(E,S,pts,sig,p) in sorted(bank.items()):
        v=[0]*128
        for x,g in zip(pts,sig):v[x]=g
        a=[(1-z)%3-1 for z in H(v)]
        A=H(a);w=sum(z!=0 for z in a);xr=0
        for x,z in enumerate(a):
            if z:xr^=x
        for k in range(w&1,14,2):
            for b in (0,1):
                par=[b^((y&xr).bit_count()&1) for y in range(128)]
                opts=[tuple(k-2*n for n in range(r,k+1,2) if (z:=2*Ay-6*(k-2*n)) in P or -z in P) for Ay,r in zip(A,par)]
                if any(not t for t in opts):continue
                Q=[int((2*Ay-6*(k-2*r))%16==4) for Ay,r in zip(A,par)]
                if degree(Q)>2:continue
                if not moment(k,opts,a[0]):continue
                mn=sum(min(Ay*t for t in T) for Ay,T in zip(A,opts))
                mx=sum(max(Ay*t for t in T) for Ay,T in zip(A,opts))
                if not any(mn<=128*(k-j)<=mx for j in range(min(1,k,13-k)+1)):continue
                peak=min(range(128),key=A.__getitem__) if -min(A)>=max(A) else max(range(128),key=A.__getitem__)
                print(s,w,k,*E,*S,key[0],b,peak,A[peak],len(opts[peak]),flush=True)
for s in map(int,sys.argv[1:] or (9,10)):
    assert s in (9,10)
    screen(s)
