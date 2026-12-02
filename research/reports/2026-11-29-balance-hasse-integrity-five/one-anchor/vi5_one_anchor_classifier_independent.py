"""Generate rooted Hasse types directly by ternary edge states, not topological order."""
from itertools import combinations,permutations,product
from vi5_robust_types import typ

def catalogue(k):
    V=tuple(range(k+1)); P=list(combinations(V,2)); R=V[1:]; out=set()
    maps=[dict(zip(V,(0,)+pi)) for pi in permutations(R)]
    for bits in product((0,1,2),repeat=len(P)):
        S={p for p,t in zip(P,bits) if t==1}|{p[::-1] for p,t in zip(P,bits) if t==2}
        if len(S)<k or all(0 not in p for p in S):continue
        G=[set() for i in V]
        for a,b in S:
            if a and b:G[a].add(b);G[b].add(a)
        Q={1}
        for _ in range(k):Q|=set().union(*(G[i] for i in Q))
        if len(Q)!=k:continue
        def reach(v, omit=None):
            T=set(); stack=[w for a,w in S if a==v and (a,w)!=omit]
            while stack:
                q=stack.pop()
                if q not in T:
                    T.add(q); stack.extend(w for a,w in S if a==q and (a,w)!=omit)
            return T
        if any(v in reach(v) for v in V):continue
        if any(w in reach(v,(v,w)) for v,w in S):continue
        out.add(min(tuple(sorted((D[a],D[b]) for a,b in S)) for D in maps))
    return out

for k in range(1,5):
    B=catalogue(k)
    assert B==set(typ(k))
    print(k,len(B))
