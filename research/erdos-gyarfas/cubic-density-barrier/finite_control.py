"""Independent four scaled literal covers of the finite-local barrier proof."""
from collections import deque

def graph(t,s):
    U=[set() for _ in range(t*s)]
    def add(rows,u,v):
        assert u!=v and v not in rows[u] and u not in rows[v]
        rows[u].add(v); rows[v].add(u)
    def new():
        U.append(set()); return len(U)-1
    pair=[]
    for layer in range(t):
        for j in range(s):
            a=layer*s+j
            arm=[]
            for d in (0,layer+1):
                b=((layer+1)%t)*s+(j+d)%s
                v=new(); arm.append(v); add(U,a,v)
                if layer<t-1:
                    add(U,v,b)
                else:
                    w=new(); add(U,v,w); add(U,w,b)
            pair.append(tuple(arm))
    # The two incoming end arms at each site on the first layer.
    for b in range(s):
        pair.append(tuple(sorted(U[b]-{u for u in U[b] if len(U[u]&set(range(t*s)))==2})))
    assert all(len(p)==2 for p in pair)
    assert sorted(u for p in pair for u in p)==list(range(t*s,len(U)))
    G=[r.copy() for r in U]
    for u,v in pair:
        assert len(U[u]&U[v])==1
        add(G,u,v)
    return U,G

def girth_leq(rows,k):
    for s in range(len(rows)):
        dist={s:0}; p={s:-1}; Q=deque([s])
        while Q:
            u=Q.popleft()
            if 2*dist[u]>=2*k:continue
            for v in rows[u]:
                if v not in dist:
                    dist[v]=dist[u]+1;p[v]=u;Q.append(v)
                elif p[u]!=v and p[v]!=u and dist[u]+dist[v]+1<=k:
                    return True
    return False

def has_length(rows,k):
    def rec(s,x,used,d):
        if d==k-1:return s in rows[x]
        return any(rec(s,y,used|{y},d+1) for y in rows[x] if y>s and y not in used)
    return any(rec(s,s,{s},0) for s in range(len(rows)))

def peel(rows,first):
    d=list(map(len,rows)); d[first]=0; q=deque([first])
    dead={first}
    while q:
        for v in rows[q.popleft()]:
            if v in dead: continue
            d[v]-=1
            if d[v]<3:
                q.append(v); dead.add(v)
    return len(dead)

for t,s in [(5,17),(6,19),(7,23),(8,29)]:
    U,G=graph(t,s); h=t*s; n=len(G)
    assert not girth_leq(U,10)
    seen={0}; todo=[0]
    for x in todo:
        for y in U[x]-seen: seen.add(y); todo.append(y)
    assert len(seen)==n and all(not (u<h and v<h) for u,row in enumerate(G) for v in row)
    assert [len(a) for a in G].count(4)==h and [len(a) for a in G].count(3)==s*(2*t+2)
    assert has_length(G,3) and not any(has_length(G,k) for k in (4,5))
    for v in range(n): assert peel(G,v)==n
    M=[set() for _ in range(h)]
    for u in range(h,n):
        p=sorted(v for v in G[u] if v<h)
        if len(p)==2:
            a,b=p; assert b not in M[a] and a//s+1==b//s
            M[a].add(b); M[b].add(a)
    assert all(sum(v//s<u//s for v in M[u])<=2 for u in range(h))
    print(f'PASS t={t}, sheets={s}, n={n}, cubic={n-h}; U girth>10, triangle-only short, all vertex deletions peel')
