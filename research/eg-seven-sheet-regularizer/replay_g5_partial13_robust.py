#!/usr/bin/env python3
"""Exact core/one-switch replay for the 238-vertex K4-lift regularizers.

The binary list must be checked separately by the supplied literal checker.
The Python solver reconstructs the immutable keyed graph and checks every
unary and higher witness, including robustness if requested.
"""
from argparse import ArgumentParser
from itertools import combinations, combinations_with_replacement
from functools import reduce
from pathlib import Path
import json
from shape_replay import graph, validate


def check_robust(row, weights, gains, radius):
    _, terms, cycle = row
    A = graph(weights, gains, tuple(tuple(t) for t in terms))
    changes = {tuple(sorted((a, b))) for a,b in zip(cycle, cycle[1:]+cycle[:1])
               if A[tuple(sorted((a, b)))] is not None}
    assert changes
    translates = [{tuple(sorted((7*(a//7)+(a+i)%7,7*(b//7)+(b+i)%7)))
                  for a,b in changes} for i in range(7)]
    universe = set.union(*translates)
    masks = {sum(1<<i for i,p in enumerate(translates) if e in p) for e in universe}
    if sum(sorted((m.bit_count() for m in masks),reverse=True)[:radius])<7:return
    assert all(reduce(int.__or__, seq)!=127
               for seq in combinations_with_replacement(sorted(masks),radius))


def read(path):
    return [json.loads(l) for l in Path(path).read_text().splitlines()]


def go(a):
    w=[1,1,2,2,1,29]
    g=[1,1,a.gain]
    U,H=read(a.unary),read(a.higher)
    if a.robust:
        for row in U+H:
            check_robust(row,w,g,a.radius)
    X=list(validate(U,w,g))
    assert all(len(t)==1 for t in X)
    excluded={t[0] for t in X}
    assert len(excluded)==len(X)
    fixed=graph(w,g,())
    pool=[(u,v,q) for u,v in combinations(range(4,34),2) for q in range(7)
          if (7*u,7*v+q) not in fixed and (u,v,q) not in excluded]
    index={e:i for i,e in enumerate(pool)}
    inc=[0]*34
    for i,(u,v,_) in enumerate(pool):
        inc[u]|=1<<i
        inc[v]|=1<<i
    bad=[inc[u]|inc[v] for u,v,_ in pool]
    bcount=0
    with Path(a.binary).open() as f:
        for line in f:
            u,v,q,x,y,r,k=map(int,line.split())
            assert len({u,v,x,y})==4 and k in (4,8,16,32)
            i,j=index[u,v,q],index[x,y,r]
            assert not bad[i]&(1<<j)
            bad[i]|=1<<j
            bad[j]|=1<<i
            bcount+=1
    supports=[sum(1<<index[e] for e in t) for t in validate(H,w,g)]
    link=[[] for _ in pool]
    for q,S in enumerate(supports):
        R=S
        while R:
            b=R&-R
            R^=b
            link[b.bit_length()-1].append((S,q))
    calls=0
    used=set()
    def search(free,avail,picked,want):
        nonlocal calls
        calls+=1
        if not want:
            return True
        if free.bit_count()<2*want:
            return False
        remaining=free
        size=10**6
        while remaining:
            bit=remaining&-remaining
            remaining^=bit
            i=bit.bit_length()-1
            count=(avail&inc[i]).bit_count()
            if count<size:
                p,size=i,count
            if not size:
                break
        K=avail&inc[p]
        while K:
            b=K&-K
            K^=b
            i=b.bit_length()-1
            known=picked|b
            live=avail&~bad[i]
            for S,q in link[i]:
                need=S&~known
                if not need:
                    used.add(q)
                    break
                if need&live==need and not need&(need-1):
                    used.add(q)
                    live&=~need
            else:
                u,v,_=pool[i]
                if search(free&~((1<<u)|(1<<v)),live,known,want-1):
                    return True
        return search(free&~(1<<p),avail&~inc[p],picked,want) if free.bit_count()>2*want else False
    assert not search((1<<34)-16,(1<<len(pool))-1,0,a.target)
    print(a.gain,a.target,"EXHAUSTED",calls,"nodes",
          len(U),bcount,len(H),"validated/independently replayed cuts",
          len(used),"higher used",flush=True)
    if a.trim:
        Path(a.trim).write_text("".join(json.dumps(H[i],separators=(",",":"))+"\n" for i in sorted(used)))


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("gain",type=int,choices=(3,5))
    p.add_argument("target",type=int)
    p.add_argument("unary")
    p.add_argument("binary")
    p.add_argument("higher")
    p.add_argument("--robust",action="store_true")
    p.add_argument("--trim")
    p.add_argument("--radius",type=int,default=2,choices=(2,3))
    a=p.parse_args()
    assert 1<=a.target<=15
    go(a)
