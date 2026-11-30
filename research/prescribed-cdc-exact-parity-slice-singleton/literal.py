#!/usr/bin/env python3
"""Independent exact physical color oracle, no use of projection recurrence."""
from itertools import product
from random import Random
from summary import summarize


def proper(tree, stem):
    if isinstance(tree, int):
        yield (1<<tree if stem&2 else 0, 1<<tree if stem&1 else 0)
        return
    l,r=tree
    a,b=[c for c in (1,2,3) if c!=stem]
    for c,d in [(a,b),(b,a)]:
        for (u,v),(x,y) in product(proper(l,c),proper(r,d)):
            yield u^x,v^y


def rand_tree(rng, n, k):
    s=[rng.randrange(k) for _ in range(n)]
    while len(s)>1:
        a=s.pop(rng.randrange(len(s)))
        b=s.pop(rng.randrange(len(s)))
        s.append((a,b))
    return s[0]


def main():
    rng=Random(509913)
    count=[0,0,0]; N=0
    for t in range(465):
        k=2+t%7
        tree=rand_tree(rng,1+(t//7)%12,k)
        truth=set(proper(tree,1))
        for x in range(k):
            result=summarize(tree,x)
            for p in (0,1):
                for bit in (0,1):
                    chosen={v[p]for v in truth if v[p]>>x&1 == bit}
                    out=result[p][bit]
                    assert len(set(out))==len(out)==min(2,len(chosen))
                    assert all(v in chosen for v in out)
                    count[len(out)]+=1;N+=1
    f=(2,(0,1))
    pts=[p for p in proper(f,1) if p[0]&1]
    assert summarize(f,0)[0][1]==(5,)
    assert len({p[0]for p in pts})==1 and len(set(pts))>1
    print("PASS independent literal slices",N,"empty/one/multiple",*count)
    print("fixed singleton high parity 5, multiple whole assignments",len(set(pts)))

if __name__=='__main__':
    main()
