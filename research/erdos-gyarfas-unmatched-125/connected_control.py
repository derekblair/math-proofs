from functools import cache
from itertools import combinations_with_replacement
from canonical_ir import canonical
from fast_ir import ends, admissible
# Independent spanning recursion restricted to connected parents.
# Any connected graph of order >1 loses a leaf of a spanning tree and stays connected.
@cache
def connected(n):
    if n==1:return ((0,),)
    seen=set()
    for G in connected(n-1):
        forbidden=[ends(G,i,2)|ends(G,i,6) for i in range(n-1)]
        for m in range(1,1<<(n-1)):
            if admissible(G,m,forbidden):
                D=tuple(a|(((m>>i)&1)<<(n-1)) for i,a in enumerate(G))+(m,)
                seen.add(canonical(D))
    return tuple(sorted(seen))
def decomps(n,start=1):
    if not n:
        yield ()
        return
    for k in range(start,n+1):
        for P in decomps(n-k,k):yield (k,)+P
def controls(n):
    results=set()
    def unions(count,order,qs):
        if not qs:
            result=[];k=0
            for B in order:
                result.extend(a<<k for a in B);k+=len(B)
            results.add(tuple(result));return
        k,m=qs[0]
        for B in combinations_with_replacement(connected(k),m):unions(count+m,order+B,qs[1:])
    from collections import Counter
    for P in decomps(n):
        Q=tuple(sorted(Counter(P).items()))
        unions(0,(),Q)
    return results
if __name__=='__main__':
    for n,c in [(8,340),(11,15362)]:
        a=controls(n)
        rows=[tuple(map(int,s.split())) for s in open(f'skeletons{n}.txt')]
        assert len(a)==len(rows)==c and a==set(rows)
        print('Connected-only generation and component multisets agree on',n,c,flush=True)
