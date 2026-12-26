#!/usr/bin/env python3
"""Normalize size-nine signed supports and apply necessary scalar phase tests."""
from pathlib import Path
import os
from collections import defaultdict
from itertools import permutations
src=Path(__file__).with_name('rank-eight-d160-w19-high-hulls.py').read_text()
exec(src.split('for k in (12,14,16,18):')[0])
P={12,-4,-20,-36}
def chi(x,y):return 1-2*((x&y).bit_count()&1)
def key(r,E,S):
    # Do not quotient by swapping extras: sorted labels already give
    # a valid (possibly redundant) normalization.
    n=len(E);counts=[0]*(1<<n)
    for x in range(r):
        counts[sum((e>>x&1)<<i for i,e in enumerate(E))]+=1
    return tuple(counts),S
def flag_vectors(r,E):
    groups=defaultdict(list)
    for i in range(r):groups[tuple(e>>i&1 for e in E)].append(i)
    for lengths in product(*(range(len(g)+1) for g in groups.values())):
        yield sum(1<<i for g,l in zip(groups.values(),lengths) for i in g[:l])
def phase_flags(k,A,vs,N):
    h=(k-2)//2
    ok=[[any((-1)**(1+h//2+n//2+b)*(2*t-6*(k-2*n)) in P for n in range(h%2,k+1,2))
        for b in (0,1)] for t in A]
    if not all(ok[i][0] for i in range(N,128)) or any(not any(x) for x in ok[:N]):return
    for v in vs:
        for b in (0,1):
            flag=[int(y<N)*(b^((y&v).bit_count()&1)) for y in range(128)]
            if all(ok[y][flag[y]] for y in range(N)):
                yield v,b,flag
cache={}
def hit(k,opts):
    if (k,opts) not in cache:cache[k,opts]=dp(k,opts)
    return cache[k,opts]
for r in ((6,) if os.getenv("R6_K6") else (4,5,6,7)):
    N=1<<r;basis=(0,*(1<<j for j in range(r)))
    bank={}
    for E in combinations([x for x in range(N) if x not in basis],9-len(basis)):
        for S in product((-1,1),repeat=len(E)):bank.setdefault(key(r,E,S),(E,S))
    C=defaultdict(int)
    for E,S in bank.values():
        a=[(((-1)**r*(r+1-2*x.bit_count()+sum(s*chi(x,e) for e,s in zip(E,S)))+1)%3)-1 for x in range(N)]
        w=(128//N)*sum(bool(x) for x in a)
        A=[(128//N)*t for t in H(a)]+[0]*(128-N)
        for k in ((6,) if os.getenv("R6_K6") else range(w&1,16,2)):
            if r==7:
                xr=0
                for x,s in enumerate(a):
                    if s:xr^=x
                for seed in (0,1):
                    if all(any((z:=2*t-6*(k-2*n)) in P or -z in P for n in range(seed^((xr&y).bit_count()&1),k+1,2)) for y,t in enumerate(A)):
                        C[k,w,'full',tuple(map(int.bit_count,E)),S]+=1;break
                continue
            if k<6 or k%2:continue
            if r==6 and hit(k,halfxor(k,A)):C[k,w,'half']+=1
            vs=tuple(flag_vectors(r,E)) if r==6 else (0,)
            for v,b,f in phase_flags(k,A,vs,N):
                if r==4 and b:continue
                if hit(k,constxor(k,A,f)):
                    C[k,w,'affine-flag' if v or b else 'reference']+=1
                    if os.getenv('R6_K6') and r==6 and k==6:
                        print(*E,*S,w,b,v)
    if not os.getenv("R6_K6"):
        for item,count in sorted(C.items()):print(r,*item,count,flush=True)
