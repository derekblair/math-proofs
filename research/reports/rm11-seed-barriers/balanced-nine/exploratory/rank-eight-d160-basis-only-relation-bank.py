#!/usr/bin/env python3
"""Signed relation orbit bank without generating the ambient GL group."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,permutations
from functools import reduce
from operator import xor
from pathlib import Path
from runpy import run_path
import sys
M=run_path(str(Path(__file__).with_name("rank-eight-d160-signed-relation-direct.py")))
recode=M["recode"]
def bank(m,r):
    d=m-r-1;n=1<<d
    assert 1<=d<=6
    units=tuple(1<<i for i in range(d));ones=n-1
    masks=tuple(x for x in range(1,n) if x.bit_count()<=2);seen=set()
    par=[[int((y&x).bit_count()%2) for x in range(n)] for y in masks]
    maps=[]
    for permutation in permutations(range(d)):
        lut=[0]*n
        for v in range(1,n):
            b=v&-v
            lut[v]=lut[v^b]^(1<<permutation[b.bit_length()-1])
        maps.append(lut)
    up=sp=nc=0
    # Row parity fixes the last redundant column after the units.
    for ex in combinations_with_replacement(range(n),m-d-1):
        z=reduce(xor,ex,ones)
        if ex and z<ex[-1]:continue
        cols=tuple(sorted((*units,*ex,z)))
        if cols in seen:continue
        if any(sum(row[x] for x in cols)<4 for row in par):continue
        up+=1;stab=set()
        L=sorted(set(cols)-{0})
        C=tuple(sorted(Counter(cols).items()))
        cs=[c for _,c in C]
        keys=[x for x,_ in C]
        for bas in combinations(L,d):
            inv={0:0}
            for i,x in enumerate(bas):
                if x in inv:break
                inv.update({y^x:t^(1<<i) for y,t in list(inv.items())})
            if len(inv)!=n:continue
            xs=[inv[k] for k in keys]
            for lut in maps:
                dst=tuple(sorted(x for j,c in zip(xs,cs) for x in (lut[j],)*c))
                seen.add(dst)
                if dst==cols:stab.add(tuple(lut[inv[x]] for x in range(n)))
        assert cols in seen and stab
        nc+=len(stab)
        c=tuple(Counter(cols).get(x,0) for x in range(n));sy=set()
        for b in range(n):
            if b in sy:continue
            sy.update(f[b] for f in stab)
            E,S=recode(d,c,b)
            sp+=1
            print(*E,*S,flush=True)
    print(f'size={m} rank={r} unsigned={up} signed={sp} normalized={len(seen)} stabilizers={nc}',file=sys.stderr)

if __name__=='__main__':bank(*map(int,sys.argv[1:]))
