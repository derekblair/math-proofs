#!/usr/bin/env python3
"""Independent literal local-order audit (not a census of full posets)."""
from fractions import Fraction as Q
from itertools import permutations,combinations
from collections import defaultdict
from random import Random
from pathlib import Path
import sys


def le(P):
    for a in permutations(range(len(P))):
        seen=0
        for i in a:
            if P[i]&~seen:break
            seen|=1<<i
        else:yield a


def glue(A,B):
    def lift(x):return (x&15)|((x>>4)<<len(A))
    C=[a|lift(b) for a,b in zip(A[:4],B[:4])]+list(A[4:])+[lift(b) for b in B[4:]]
    K=[sum(((C[j]>>i)&1)<<j for j in range(len(C))) for i in range(len(C))]
    for i,j in permutations(range(len(C)),2):
        if K[i]>>j&1:continue
        seen={i};todo=[i]
        while todo:
            u=todo.pop()
            for v in range(len(C)):
                if v not in seen and K[u]>>v&1:seen.add(v);todo.append(v)
        if j in seen:C[j]|=1<<i
    return C


def code(a):
    z=0
    for i in a:z=8*z+i
    return z


def compatible(P,pi,end):
    fib=defaultdict(list); orders=list(le(P))
    W=[(i,j) for i,j in permutations(range(len(P)),2)
       if not (P[j]>>i&1) and not (P[i]>>j&1)]
    for a in orders:
        p=tuple(a.index(u) for u in range(len(P)))
        fib[p[:4]].append(p)
    C={ij:tuple(3*sum(pos[ij[0]]<pos[ij[1]] for pos in A)-2*len(A)
                for A in fib.values()) for ij in W}
    W=set(W);bad={}
    def feasible(v,w):
        S=set(zip(v,w))
        if any(x>0 and y>0 for x,y in S):return True
        left=[Q(-y,x) for x,y in S if x>0]
        right=[Q(y,-x) if x else float('inf') for x,y in S if y>0]
        return bool(left and right and min(left)<max(right))
    out=set()
    for a in orders:
        if tuple(i for i in a if i<4)!=pi:continue
        E=[(i,j) for i,j in combinations(a,2) if (i,j) in W]
        if any(max(C[e])<=0 for e in E):continue
        ok=True
        for e,f in combinations(E,2):
            k=tuple(sorted((e,f)))
            if k not in bad:bad[k]=not feasible(C[e],C[f])
            if bad[k]:ok=False;break
        if ok:out.add((code(i for i in a if i<end),
                       code(i if i<4 else i-end+4 for i in a if i<4 or i>=end)))
    return out


def run(shape,pi):
    key=f'nonchain-{shape}-'+''.join(map(str,pi))
    src=iter(map(int,Path(f'input-{shape}.txt').read_text().split()))
    P=tuple([next(src) for _ in range(next(src))] for _ in range(next(src)))
    dat=iter(Path(key+'.signatures').read_text().splitlines());assert int(next(dat))==len(P)
    opts=[]
    for b in P:
        h,*Q0=map(int,next(dat).split());assert h==len(Q0);assert set(Q0)=={x for x,y in compatible(b,pi,len(b))}
        opts.append(Q0)
    rel={}
    for a in dat:
        i,j,n,*S=map(int,a.split())
        assert len(S)==2*n and len(set(zip(S[::2],S[1::2])))==n
        rel[i,j]=set(zip(S[::2],S[1::2]))
    edges=[tuple(map(int,a.split())) for a in Path(f'pairs-{shape}.txt').read_text().splitlines()]
    rng=Random(722515)
    yes=[e for e in edges if e in rel]
    no=[e for e in edges if e not in rel and opts[e[0]] and opts[e[1]]]
    found=0
    for i,j in rng.sample(yes,36)+rng.sample(no,24):
        got=compatible(glue(P[i],P[j]),pi,len(P[i]))
        assert got==rel.get((i,j),set()),(i,j,got,rel.get((i,j)))
        found+=len(got)
    print(len(opts),"individual options sets; 60 full projected relations;",found,"independent passing tuples")


if __name__=='__main__':
    run(int(sys.argv[1]),tuple(map(int,sys.argv[2])))
