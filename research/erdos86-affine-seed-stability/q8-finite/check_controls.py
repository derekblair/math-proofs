#!/usr/bin/env python3
"""Independent controls for deletion relaxations and facet splices."""
from itertools import combinations, product
from pathlib import Path
import json
import random
import exact_radius
from pack_facets import facet_rows, catalogue_rows

def local_graph(n):
    edges=[(x,x^(1<<i)) for x in range(1<<n) for i in range(n) if not x>>i&1]
    squares=[]
    for i,j in combinations(range(n),2):
        for x in range(1<<n):
            if not (x>>i&1 or x>>j&1):
                squares.append(frozenset(((x,x^(1<<i)),(x,x^(1<<j)),
                  (x^(1<<i),x^(1<<i)^(1<<j)),(x^(1<<j),x^(1<<i)^(1<<j)))))
    return edges,squares

def test_radius():
    import contextlib,io
    saved=(exact_radius.sqs,exact_radius.edges,exact_radius.ind)
    rng=random.Random(823)
    extra=0
    count=0
    for n in (3,4):
        E,Q=local_graph(n)
        exact_radius.edges=E
        exact_radius.ind={e:i for i,e in enumerate(E)}
        exact_radius.sqs=[tuple(exact_radius.ind[e] for e in q) for q in Q]
        for case in range(64):
            gauge=[rng.randrange(2) for _ in range(1<<n)]
            S={e for e in E if gauge[e[0]]^gauge[e[1]]
                 ^ ((e[0]&((e[0]^e[1])-1)).bit_count()&1)}
            assert all(len(q&S)%2 for q in Q)
            blockers={e:[q-{e} for q in Q if e in q and len(q&S)==3] for e in set(E)-S}
            for r in (0,1,2,3):
                got=False
                for k in range(r+1):
                    for removal in combinations(S,k):
                        R=set(removal)
                        enabled=[e for e,L in blockers.items() if all(q&R for q in L)]
                        if len(enabled)>k:
                            got=True
                            break
                    if got:
                        break
                with contextlib.redirect_stdout(io.StringIO()):
                    answer=exact_radius.scan(S,r)
                assert (answer is not None)==got
                count+=1;extra+=got
    exact_radius.sqs,exact_radius.edges,exact_radius.ind=saved
    assert extra not in (0,count)
    print('literal radius positive/negative controls:',count,'positive',extra)

def independent_intersection_match(A,B,n):
    N=1<<n
    mid={x:A[x]&B[x] for x in range(N)}
    L=[x for x in range(N) if x.bit_count()%2==0]
    nbr={x:{x^(1<<i) for i in range(n) if (mid[x]>>i)&1} for x in L}
    # Literal Hall deficiency over subsets of left (small n only).
    best=n+N
    for m in range(1<<len(L)):
        U={L[i] for i in range(len(L)) if m>>i&1}
        best=min(best,len(L)-len(U)+len(set().union(*(nbr[x] for x in U))))
    return N-best

def test_facets():
    E,Q=local_graph(3)
    cube4,square4=local_graph(4)
    rng=random.Random(824)
    for t in range(100):
        maps=[]
        es=[]
        for j in range(2):
            bits=[0]*8
            s=set()
            for e in rng.sample(E,len(E)):
                s.add(e)
                if any(q<=s for q in Q):
                    s.remove(e)
                    continue
                a,b=e
                bits[a]|=a^b
                bits[b]|=a^b
            maps.append(bits)
            es.append(s)
        best=0
        for z in range(256):
            X={*es[0],*((a+8,b+8) for a,b in es[1]),
                *((x,x+8) for x in range(8) if z>>x&1)}
            if not any(q<=X for q in square4):
                best=max(best,z.bit_count())
        assert independent_intersection_match(*maps,3)==best
    print('facet splicing identity against literal Q4 checking: 100')

if __name__=='__main__':
    test_radius()
    test_facets()
