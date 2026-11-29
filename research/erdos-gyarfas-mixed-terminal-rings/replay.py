#!/usr/bin/env python3
"""Literal graph controls for the cycle-length formulas."""
from collections import defaultdict
from itertools import combinations, product
from random import Random

def canonical(a,b):
    return min(a,b),max(a,b)

def neighbors(edges):
    g=defaultdict(set)
    for a,b in edges:
        assert a!=b
        g[a].add(b)
        g[b].add(a)
    return g

def paths(edges,a,b):
    g=neighbors(edges)
    def go(u,seen):
        if u==b:
            return {len(seen)-1}
        return set().union(*(go(w,seen|{w}) for w in g[u]-seen))
    return go(a,{a})

def cycles(edges):
    g=neighbors(edges)
    out=set()
    def go(v,seen):
        for w in g[v]:
            if w==min(seen) and len(seen)>2:
                out.add(len(seen))
            elif w>min(seen) and w not in seen:
                go(w,seen|{w})
    for root in g:
        go(root,{root})
    return out

def plug(bs,term,extras=()):
    raw=[]
    for i,(size,edges) in enumerate(bs):
        a,b=term[i]
        labels=[a,b]+[(i+1)*20+j for j in range(2,size)]
        raw.extend(canonical(labels[u],labels[v]) for u,v in edges)
    edges=set(raw)|{canonical(u,v) for u,v in extras}
    assert min(map(len,neighbors(edges).values()))>=3
    return edges

def random_block(rng,edge):
    while True:
        size=rng.choice([4,5,6])
        es={(u,v) for u,v in combinations(range(size),2) if rng.random()<0.65}
        es.discard((0,1))
        if edge:
            es.add((0,1))
        g=neighbors(es)
        if min(len(g[j]) for j in range(2,size))>=3 and min(len(g[j]) for j in (0,1))>=2:
            return size,es

def add(s,*others):
    for z in others:
        s={x+y for x,y in product(s,z)}
    return s

def dyadic(n):
    return n>0 and n&(n-1)==0

def main():
    rng=Random(9398141)
    sizes=[]
    for r in (2,3,4):
        for _ in range(44):
            flags=[rng.randrange(2) for _ in range(r)]
            blocks=[random_block(rng,e) for e in flags]
            spec=[paths(e,0,1) for _,e in blocks]
            internal=set.union(*(cycles(e) for _,e in blocks))
            ring=plug(blocks,[(i,(i+1)%r) for i in range(r)])
            f=spec if r>2 or not all(flags) else [s-{1} for s in spec]
            assert cycles(ring)==internal|add(*f)
            assert len(neighbors(ring))==sum(n-1 for n,_ in blocks)
            if r==2:
                for term,extra,shift in (
                    ([(0,1),(0,2)],[(1,2)],1),
                    ([(0,1),(2,3)],[(0,2),(1,3)],2)
                ):
                    g=plug(blocks,term,extra)
                    assert cycles(g)==internal|{v+shift for v in add(*spec)}
                    assert len(neighbors(g))==sum(n for n,_ in blocks)-2+shift
        sizes.append((r,44))
    same=0
    mixed=0
    # 3 shells each, at least one lower block and at most 4 of them.
    # Verify every shell choice by integral interval endpoints.
    q,B=4,2
    ds=[2**(6+9*i) for i in range(q)]
    shells=[[(d<<t,7*(d<<t)//4) for t in range(B+1)] for d in ds]
    for d,L in zip(ds,shells):
        assert any(lo<=2*d<=hi for lo,hi in L)
        for r in range(1,201):
            k=1<<(r-1).bit_length()
            assert r<=k<=2*r and dyadic(d*k)
            same+=1
    for i in range(1,q):
        for r in range(1,q+1):
            for js in product(range(i),repeat=r):
                for (a,b),*l in product(shells[i],*(shells[j] for j in js)):
                    lo=a+sum(x for x,_ in l)
                    hi=b+sum(y for _,y in l)
                    assert a<lo<=hi<2*a, (i,js,lo,hi)
                    mixed+=1
    print('literal rings:',sizes,'and 88 shifted two-block splices')
    print('same-block rings:',same,'mixed blocked interval choices:',mixed)

if __name__=='__main__':
    main()
