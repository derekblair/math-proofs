#!/usr/bin/env python3
from functools import cache

def partitions(n, lo=1):
    if not n:
        yield ()
    for x in range(lo,n+1):
        for p in partitions(n-x,x):
            yield (x,)+p

def states(w,radius):
    targets={2} if radius==1 else {2,6}
    visiting=set()
    @cache
    def longest(C,A):
        assert (C,A) not in visiting, 'unbounded recurring state'
        visiting.add((C,A))
        live=[i for i,c in enumerate(C) if c]
        ans=0
        for i,u in enumerate(live):
            for v in live[i+1:]:
                def forbidden(d,x,seen):
                    if x==v:
                        return d in targets
                    if d==2*radius:
                        return False
                    return any(forbidden(d+1,y,seen|1<<y)
                               for y in A[x] if not (seen>>y&1))
                if forbidden(0,u,1<<u):
                    continue
                b=len(C)
                B=[list(row) for row in A]+[[u,v]]
                B[u].append(b);B[v].append(b)
                D=list(C)+[2]
                D[u]-=1;D[v]-=1
                keep={i for i,d in enumerate(D) if d}
                for _ in range(radius):
                    keep|={j for i in keep for j in B[i]}
                sites=sorted(keep); ren={x:j for j,x in enumerate(sites)}
                NC=tuple(D[i] for i in sites)
                NA=tuple(tuple(ren[j] for j in B[i] if j in keep) for i in sites)
                ans=max(ans,1+longest(NC,NA))
        visiting.remove((C,A))
        return ans
    lens=[(p,longest(p,((),)*len(p))) for p in partitions(w)]
    return lens,longest.cache_info().currsize

EXPECTED_R3=[(0,1),(1,3),(3,14),(5,186),(8,26358)]
for w,(length,expected_states) in enumerate(EXPECTED_R3,1):
    a,n=states(w,3)
    assert max(x for p,x in a)==length and n==expected_states
    print('C4,C8 excluded | width',w,'|',a,'| states',n)
for w,length in [(1,0),(2,1),(3,3),(4,5)]:
    a,n=states(w,1)
    assert max(x for p,x in a)==length
    print('C4 excluded    | width',w,'| max',length,'| states',n)
