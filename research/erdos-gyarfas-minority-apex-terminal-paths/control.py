from collections import Counter, deque
from itertools import combinations, product

def make(n, edges):
    h={i:set() for i in range(n)}
    for x,y in edges:
        h[x].add(y);h[y].add(x)
    return h

def links(h):
    return {(x,y) for x in h for y in h[x] if x<y}

def add(h,x,y):
    h[x].add(y);h[y].add(x)

def remove(h,x,y):
    h[x].remove(y);h[y].remove(x)

def delete(h,x):
    for y in tuple(h[x]): h[y].remove(x)
    del h[x]

def clone(h):
    return {x:set(nb) for x,nb in h.items()}

def identify(h,x,y):
    assert x!=y and y not in h[x]
    for u in tuple(h[y]): add(h,x,u)
    delete(h,y)

def coloring(h):
    root=min(h)
    c={root:0}; q=deque([root])
    while q:
        x=q.popleft()
        for y in h[x]:
            if y not in c: c[y]=1-c[x];q.append(y)
            else: assert c[y]!=c[x]
    assert len(c)==len(h)
    return c

def cycle_lengths(h, limit=None):
    ans=set()
    limit=len(h) if limit is None else limit
    for v in sorted(h):
        def visit(u,seen):
            for w in h[u]:
                if w==v and len(seen)>=3: ans.add(len(seen))
                if w>v and w not in seen and len(seen)<limit: visit(w,seen|{w})
        visit(v,{v})
    return ans

def paths(h, x, y):
    ans=set()
    def visit(u, seen):
        if u==y:ans.add(len(seen)-1);return
        for v in h[u]-seen: visit(v,seen|{v})
    visit(x,{x})
    return ans

def reducer(h):
    h=clone(h);leaf=0
    while any(len(adj)==1 for adj in h.values()):
        x=next(u for u,adj in h.items() if len(adj)==1);delete(h,x);leaf+=1
    assert h and min(map(len,h.values()))>=2
    c=coloring(h)
    d=[x for x in h if len(h[x])==2]
    assert len(d)<=2
    if len(d)==0: return h,"none",leaf
    if len(d)==1:
        x=d[0]; y=next(u for u in h if u!=x and c[u]==c[x])
        add(h,x,y); return h,"one",leaf
    x,y=d
    if c[x]==c[y]:
        add(h,x,y); return h,"same",leaf
    if y not in h[x]:
        identify(h,x,y); return h,"opposite",leaf
    a,=h[x]-{y}; b,=h[y]-{x}
    delete(h,x);delete(h,y);identify(h,a,b)
    return h,"adjacent",leaf

def projective(q):
    pts=[]
    for v in product(range(q),repeat=3):
        j=next((x for x in v if x),0)
        if j==1:pts.append(v)
    n=len(pts)
    return make(2*n,[(i,n+j) for i,v in enumerate(pts) for j,w in enumerate(pts)
                     if sum(a*b for a,b in zip(v,w))%q==0])

def append_leaf(h,x):
    w=max(h)+1;h[w]=set();add(h,x,w);return w

def fork(h,x):
    v=append_leaf(h,x);append_leaf(h,v);append_leaf(h,v)


# Build fixed small incidence fixtures: all but chosen low-degree vertices
# stay at degree 3 or 4, after deleting edges from the order-26 plane.
from random import Random
rng=Random(553)
base=projective(3)
checks=Counter()
for attempt in range(140):
    g=clone(base)
    xs=rng.sample(range(13),2)
    q=rng.randrange(13,26)
    for x in [q]+xs:
        while len(g[x])>2:
            pool=[v for v in sorted(g[x]) if v in xs or len(g[v])>=4]
            if not pool: break
            remove(g,x,rng.choice(pool))
    want=set(xs+[q])
    if any(len(nb)<2 for nb in g.values()) or {u for u,nb in g.items() if len(nb)==2}!=want:
        continue
    k=g[q]&set(xs)
    if len(k)>1:continue
    # Use one arbitrary high or low p whenever no adjacency forces it.
    ps=sorted(k) if k else [x for x in (xs[0], rng.randrange(13))]
    for p in sorted(set(ps)):
        original=clone(g);hub=append_leaf(original,q)
        for x in xs:add(original,x,hub)
        h=clone(g)
        pq=q in h[p]
        if pq: remove(h,p,q)
        identify(h,p,q)
        for x in xs:
            if x!=p:
                assert x not in h[p]
                add(h,p,x)
        assert min(map(len,h.values()))>=3
        def simple_paths(h, a, b, limit):
            lengths=set()
            def visit(v,seen):
                if v==b:lengths.add(len(seen)-1);return
                if len(seen)>limit:return
                for w in h[v]-seen:visit(w,seen|{w})
            visit(a,{a});return lengths
        avoid=clone(g);delete(avoid,p)
        bad=({m for m in cycle_lengths(h,8) if m%2==0} - cycle_lengths(original,8))
        cert={n+1 for x in set(xs)-{p} for n in simple_paths(avoid,q,x,7)}
        assert bad<=cert
        def audit_routes(path):
            end0,end1=path[0],path[-1]
            if end0>=end1 : return
            L=len(path)+1
            def kind(x):
                if x in set(xs)-{p}: return 'new'
                if x in g[p]: return 'p'
                assert x in g[q]
                return 'q'
            sides=[kind(end0),kind(end1)]
            def cyc(H,v):
                return all(b in H[a] for a,b in zip(v,v[1:]+v[:1]))
            assert all(x not in (p,q) for x in path)
            key='/'.join(sorted(sides))
            if sides[0]==sides[1]=='new':assert cyc(original,[hub]+path)
            elif sides[0]==sides[1]:assert cyc(g,[(p if sides[0]=='p' else q)]+path)
            elif key=='new/p' or key=='p/q':assert L%2
            else:
                seq=path if sides[0]=='q' else path[::-1]
                assert len(seq)==L-1 and seq[0] in g[q] and seq[-1] in set(xs)-{p}
                assert all(y in g[x] for x,y in zip(seq,seq[1:]))
                assert L%2==0
            checks['route '+key]+=1
        def visit(v,path):
            if len(path)>=2 and p in h[v]:audit_routes(path)
            if len(path)>=7:return
            for v2 in h[v]:
                if v2!=p and v2 not in path:visit(v2,path+[v2])
        for z in sorted(h[p]):visit(z,[z])
        checks['fixtures']+=1; checks['adjacent_identifications']+=int(pq)
        checks['new_even_lengths_checked']+=len(bad)
assert checks['fixtures']>0
print(dict(checks))
