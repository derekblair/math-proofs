from itertools import combinations
from functools import lru_cache

@lru_cache(None)
def small_core(n):
    E=list(combinations(range(n),2))
    out=[]
    for bits in range(1<<len(E)):
        adj=[0]*n
        for k,(i,j) in enumerate(E):
            if (bits>>k)&1: adj[i]|=1<<j; adj[j]|=1<<i
        if any((adj[i]&adj[j]).bit_count()>1 for i,j in E):
            continue
        near=[adj[i]|sum(1<<j for j in range(n) if adj[i]&adj[j]) for i in range(n)]
        out.append((bits.bit_count(),tuple(near)))
    return out

@lru_cache(None)
def attach(near,a):
    n=len(near)
    if a>=n:return n
    bysize=sorted(range(n), key=lambda i:-near[i].bit_count())
    ids=[0]*a
    def visit(i,c):
        if i==n:return c
        u=bysize[i]
        best=visit(i+1,c)
        for g,w in enumerate(ids):
            if w&near[u]:continue
            ids[g]=w|(1<<u)
            best=max(best,visit(i+1,c+1))
            ids[g]=w
            if not w:break
        return best
    return visit(0,0)

# With a=0 only the unrestricted local C4 maximum matters. A separate
# prune-on-pair-insertion traversal is used here to avoid scanning 2^28 masks.
def c4_max(n):
    E=list(combinations(range(n),2)); adj=[0]*n; best=0
    def go(k,m):
        nonlocal best
        if m+len(E)-k<=best:return
        if k==len(E):best=max(best,m);return
        v,w=E[k]
        # When attaching v--w, count potential second common neighbors
        # for pairs {v,u} with u adjacent to w, and vice versa.
        allowed=all(not (adj[v]&adj[u]) for u in range(n) if (adj[w]>>u)&1)
        if allowed:
            adj[v]^=1<<w;adj[w]^=1<<v
            go(k+1,m+1)
            adj[v]^=1<<w;adj[w]^=1<<v
        go(k+1,m)
    go(0,0)
    return best

for r in range(2,9):
    scores={}
    for a in range(r+1):
        for nu in range(2):
            b=r-a-nu
            if b<0:continue
            if a==0:
                score=c4_max(b)-b-nu
            else:
                if b>6 and nu==0:
                    # a=1 attachment is packing at distance ≥3. Local core
                    # n=7 has only 2^21 labelled candidates.
                    assert b==7
                score=max(m+attach(near,a)+nu*a-b-nu for m,near in small_core(b))
            scores[a,nu]=score
    best=max(scores.values())
    possible=sorted({a for (a,nu),v in scores.items() if v==best})
    print(r,best,possible,flush=True)
    assert best==r-2
    assert possible==({2:[1,2],7:[3,6],8:[4,7]}.get(r,[r-1]))
