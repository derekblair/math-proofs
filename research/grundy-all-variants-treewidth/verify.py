from itertools import combinations,product
from functools import lru_cache
from random import Random

def direct(rows,kind):
    n=len(rows)
    @lru_cache(None)
    def visit(S):
        covered=0
        for v in range(n):
            if S>>v&1: covered |= rows[v] | ((1<<v) if kind=='Z' else 0)
        out=0
        for v in range(n):
            if S>>v&1:continue
            allowed=rows[v] | ((1<<v) if kind in ('L','localL') else 0)
            if kind=='localL':allowed &= S | (1<<v)
            if allowed&~covered:out=max(out,1+visit(S|1<<v))
        return out
    return visit(0)

def model(rows,kind):
    n=len(rows)
    # Each row has one open/diagonal/private witness; chosen witness slots distinct.
    options=[]
    for v in range(n):
        cand=[w for w in range(n) if rows[v]>>w&1]
        if kind in ('L','localL'):cand.append(n+v)
        options.append([-1]+cand)
    best=0;checks=0
    for W in product(*options):
        chosen=[v for v,w in enumerate(W) if w>=0]
        if len(chosen)<=best:continue
        if len(set(W[v] for v in chosen))!=len(chosen):continue
        Z=set(chosen)
        if kind=='localL' and any(W[v]<n and W[v] not in Z for v in chosen):continue
        # Construct DAG on rows and witness slots, not direct sequence order.
        nodes=set(chosen)|{n+W[v] for v in chosen}
        arcs={x:set() for x in nodes}
        for v in chosen:
            w=W[v]; wv=w%n
            arcs[v].add(n+w)
            for u in chosen:
                if u==v:continue
                if (rows[u]>>wv&1) or (kind=='Z' and u==wv):
                    arcs[n+w].add(u)
            if kind=='localL' and w<n:arcs[w].add(v)
        checks+=1
        indeg={x:0 for x in nodes}
        for ys in arcs.values():
            for y in ys:indeg[y]+=1
        stack=[x for x in nodes if indeg[x]==0];seen=0
        while stack:
            x=stack.pop();seen+=1
            for y in arcs[x]:
                indeg[y]-=1
                if indeg[y]==0:stack.append(y)
        if seen==len(nodes):best=len(chosen)
    return best,checks

def rows(n,E):
    r=[0]*n
    for i,j in E:r[i]|=1<<j;r[j]|=1<<i
    return r
cnt=checks=0
def test(r):
    global cnt,checks
    for k in ('Z','L','localL'):
        out,c=model(r,k); want=direct(r,k)
        assert out==want,(r,k,out,want)
        cnt+=1;checks+=c
for n in range(1,6):
    p=list(combinations(range(n),2))
    for b in range(1<<len(p)):test(rows(n,[e for t,e in enumerate(p) if b>>t&1]))
rng=Random(20261208)
for _ in range(100):
    test(rows(6,[e for e in combinations(range(6),2) if rng.randrange(2)]))
print('PASS',cnt,'graph-variant comparisons;',checks,'distinct-slot DAG checks')
