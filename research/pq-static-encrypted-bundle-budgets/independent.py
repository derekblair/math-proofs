from itertools import combinations
from sys import argv

LEAVES = [
    [(0,1,2,3)],
    [(0,1,2,3,4,5,6)],
    [(0,1,2),(3,4,5,6)],
    [(0,1,2),(0,3,4,5)],
    [(0,1,2),(0,3,1,4)],
]

def replay(i):
    cycles=LEAVES[i]
    excluded={tuple(sorted((x,y))) for c in cycles for x,y in zip(c,c[1:]+c[:1])}
    edges=[e for e in combinations(range(11),2) if e not in excluded]
    ix={p:j for j,p in enumerate(edges)}
    # The opposite edge order is fixed, not MRV. Require exact remaining count.
    by=[[] for _ in edges]
    for v in combinations(range(10,-1,-1),3):
        pairs=list(combinations(sorted(v),2))
        if not all(p in ix for p in pairs):
            continue
        bits=sum(1<<ix[p] for p in pairs)
        pts=sum(1<<a for a in v)
        for p in pairs:
            by[ix[p]].append((bits,pts))
    roster=[]
    count=0
    survivors=0
    maxdepth=0
    def check():
        nonlocal survivors
        for j,a in enumerate(roster):
            for k in range(j+1,len(roster)):
                pool=2047-(a | roster[k])
                can=False
                # Test deletion from the full available label set, using
                # only the non-revoked holdings intersected with that pool.
                need={x&pool for h,x in enumerate(roster) if h not in (j,k)}
                assert 0 not in need
                labels=[1<<x for x in range(11) if (pool>>x)&1]
                for removed in combinations(labels,len(labels)-4):
                    rem=sum(removed)
                    if all(x & ~rem for x in need):
                        can=True
                        break
                if not can:
                    return
        survivors+=1
    def go(rest):
        nonlocal count,maxdepth
        if not rest:
            assert len(roster)==(17 if i==0 else 16)
            count+=1
            check()
            return
        e=rest.bit_length()-1
        for bits,pts in by[e]:
            if rest&bits==bits:
                roster.append(pts)
                go(rest-bits)
                roster.pop()
    go((1<<len(edges))-1)
    print(i,count,survivors,flush=True)
    assert survivors==0
for i in (map(int,argv[1:]) if len(argv)>1 else range(5)):
    replay(i)
