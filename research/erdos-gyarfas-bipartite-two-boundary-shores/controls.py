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

totals=Counter()
def check(h,limit=None):
    coloring(h)
    assert len(h)>=3 and sum(len(nb)<3 for nb in h.values())<=2
    a=cycle_lengths(h,limit);assert 4 not in a
    b,case,pruned=reducer(h)
    assert 0<len(b)<=len(h) and min(map(len,b.values()))>=3
    assert not ({k for k in cycle_lengths(b,limit) if k%2==0} - a)
    totals[case]+=1
    totals["pruned controls"]+=int(pruned>0)

q2=projective(2)
check(q2)
for x,y in sorted(links(q2)):
    g=clone(q2);remove(g,x,y);check(g)
    z=append_leaf(g,x);append_leaf(g,y);check(g)
    t=clone(q2);remove(t,x,y);a=append_leaf(t,x);b=append_leaf(t,y);add(t,a,b);check(t)
q3=projective(3)
for x in range(13):
    for a,b in combinations(sorted(q3[x]),2):
        h=clone(q3);remove(h,x,a);remove(h,x,b);check(h,8)
        if a==min(q3[x]):fork(h,x);check(h,8)
for x in range(6):
    y=x+1
    for a,b in combinations(sorted(q3[x]),2):
        c,d=next(v for v in combinations(sorted(q3[y]),2) if not set(v)&{a,b})
        h=clone(q3)
        for v,w in ((x,a),(x,b),(y,c),(y,d)):remove(h,v,w)
        check(h,8)

p=make(10,[(i,(i+1)%5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]
       +[(i,i+5) for i in range(5)])
for x,y in sorted(links(p)):
    h=clone(p);remove(h,x,y)
    assert paths(h,x,y)=={4,5,7,8}
    assert 8 in cycle_lengths(h)
print("fixtures by transformation:",dict(sorted(totals.items())))
print("Petersen: 15 deleted edges; all terminal spectra {4,5,7,8}; internal C8 confirmed")
