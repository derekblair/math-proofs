import itertools
from collections import Counter

def trees(n):
    seen=set()
    for word in itertools.product(range(n),repeat=n-2):
        degree=[1+word.count(i) for i in range(n)]
        if max(degree)>3: continue
        rem=degree[:]; adj=[set() for _ in degree]
        for v in word:
            u=rem.index(1); rem[u]-=1; rem[v]-=1
            adj[u].add(v); adj[v].add(u)
        u,v=[i for i in range(n) if rem[i]==1]
        adj[u].add(v); adj[v].add(u)
        def shape(v,p):
            return '('+''.join(sorted(shape(w,v) for w in adj[v] if w!=p))+')'
        key=min(shape(v,-1) for v in range(n))
        if key not in seen:
            seen.add(key); yield degree,adj

def cycle(g,k):
    def walk(r,v,used):
        if len(used)==k:return r in g[v]
        return any(w>r and w not in used and walk(r,w,used|{w}) for w in g[v])
    return any(walk(r,r,{r}) for r in g)

def graph(n,edges,delta):
    g={v:set() for v in range(2*n+sum(delta))}
    z=2*n
    for (u,v),d in zip(edges,delta):
        for _ in range(d):
            g[u].add(z);g[z].add(u);u=z;z+=1
        if v in g[u]:return None
        g[u].add(v);g[v].add(u)
    return g

counts=Counter()
for n in range(2,7):
    for deg,t in trees(n):
        edges=[(2*u,2*u+1) for u in range(n) for _ in range(3-deg[u])]
        interfaces=[(u,v) for u in range(n) for v in t[u] if u<v]
        edges += [(2*u+i,2*v+i) for u,v in interfaces for i in range(2)]
        f=[(u,v) for u,v in interfaces if max(deg[u],deg[v])<=2]
        match=max(len(s) for k in range(n//2+1)
                  for s in itertools.combinations(f,k)
                  if len(set(itertools.chain.from_iterable(s)))==2*k)
        bound=deg.count(1)+match
        found=False
        # Exhaust all allocations strictly below the claimed minimum, then at
        # the minimum in order to check existence and the equality C8 restriction.
        def allocations(m,q):
            if not m:
                if q==0:yield ()
                return
            for d in range(q+1):
                for suffix in allocations(m-1,q-d):
                    yield (d,)+suffix
        for q in range(bound+1):
            for d in allocations(len(edges),q):
                g=graph(n,edges,d);counts['allocations']+=1
                if g is not None and not cycle(g,4):
                    assert q==bound
                    if 3*q==n+5:assert cycle(g,8)
                    found=True
        assert found
        counts['trees']+=1
print(dict(counts))
