#!/usr/bin/env python3
"""Necessary scalar and moment screens on the direct signed hull banks."""
from pathlib import Path
from runpy import run_path
from itertools import product
from collections import defaultdict
import sys,os
TOTAL=int(os.environ.get("W9_TOTAL","9"))

here=Path(__file__).parent
old=(here/'rank-eight-d160-w15-size9-scalar-screen.py').read_text()
ns={'__file__':str(here/'rank-eight-d160-w15-size9-scalar-screen.py')}
exec(old.split('for r in ((6,) if')[0],ns)
new={};exec((here/"rank-eight-d160-w13-full-nine-ten-screen.py").read_text().split("for s in map(int,sys.argv")[0],new)
P={12,-4,-20,-36}

def H(a):
    a=list(a)
    for b in range((len(a)-1).bit_length()):
        d=1<<b
        for x in range(len(a)):
            if not x&d:a[x],a[x|d]=a[x]+a[x|d],a[x]-a[x|d]
    return a

def screen(m,r,lines):
    num=m-r-1
    rankCount=defaultdict(int)
    for line in lines:
        z=tuple(map(int,line.split()))
        assert len(z)==2*num
        E,S=z[:num],z[num:]
        v=[0]*(1<<r)
        for y in [0,*[1<<i for i in range(r)]]:v[y]=1
        for e,s in zip(E,S):
            assert not v[e] and s in (-1,1)
            v[e]=s
        a=[(((-1)**r*u+1)%3)-1 for u in H(v)]
        w=(128>>r)*sum(bool(x) for x in a)
        A=[(128>>r)*u for u in H(a)]+[0]*(128-(1<<r))
        cell=(E,S)
        if r==7:
            xr=0
            for x,t in enumerate(a):
                if t:xr^=x
            for k in range(w%2,TOTAL+1,2):
                for bb in (0,1):
                    pp=[bb^((xr&y).bit_count()&1) for y in range(128)]
                    opts=[tuple(k-2*n for n in range(p,k+1,2) if (x:=2*Ay-6*(k-2*n)) in P or -x in P) for Ay,p in zip(A,pp)]
                    if any(not val for val in opts):continue
                    if new['degree']([((2*Ay-6*(k-2*p))&15)==4 for Ay,p in zip(A,pp)])>2:continue
                    if not new['moment'](k,opts,a[0]):continue
                    mn=sum(min(z*t for t in g) for z,g in zip(A,opts))
                    mx=sum(max(z*t for t in g) for z,g in zip(A,opts))
                    cap=0
                    if not any(mn<=128*(k-j)<=mx for j in range(min(cap,k,TOTAL-k)+1)):continue
                    rankCount[k]+=1
                    print(m,r,w,k,'full',*E,*S,bb)
        else:
            for k in (6,8):
                if r==6 and ns['hit'](k,ns['halfxor'](k,A)):
                    rankCount[k]+=1
                    print(m,r,w,k,'half',*E,*S)
                vs=tuple(ns['flag_vectors'](r,E)) if r==6 else (0,)
                for v,b,f in ns['phase_flags'](k,A,vs,1<<r):
                    if r==4 and b:continue
                    if ns['hit'](k,ns['constxor'](k,A,f)):
                        rankCount[k]+=1
                        print(m,r,w,k,'flag',*E,*S,b,v)
    print(f'size={m} rank={r} counts={sorted(rankCount.items())}',file=sys.stderr)
if __name__=='__main__':
    m,r=map(int,sys.argv[1:])
    assert (m,r) in [(10,4),(11,4),(10,5),(10,6),(10,7),(11,6),(11,7),(12,7),(13,7)]
    screen(m,r,sys.stdin)
