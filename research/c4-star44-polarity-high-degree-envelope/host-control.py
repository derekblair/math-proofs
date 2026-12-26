from itertools import combinations

def check(G):
    n=len(G)
    k=min(map(len,G))
    H={i for i in range(n) if len(G[i])==k+1}
    L=set(range(n))-H
    assert H and L and max(map(len,G))==k+1
    D=[set() for _ in G]
    for u,v in combinations(range(n),2):
        r=len(G[u]&G[v]); assert r<=1
        if r==0:D[u].add(v);D[v].add(u)
    for i in range(n):
        d=len(G[i]); a=len(G[i]&H)
        assert len(D[i])==n-1-d*(k-1)-a
        for j in range(n):
            assert len(G[i]&D[j])-len(D[i]&G[j])==(d-len(G[j]))*(j not in G[i])
    ell=len(L); h=len(H); t=n-1-k*(k-1); s=t-(k-1)
    K=(t+1)**2//4
    DL=sum(K-len(G[v]&H)*(t+1-len(G[v]&H)) for v in L)
    DH=sum((k-len(G[v]&H))*(s-len(G[v]&H)) for v in H)
    HH=sum(len(D[v]&H) for v in H)
    assert (K-h)*ell==DL+DH+HH
    return n,k,h,(K-h)*ell,DL,DH,HH

def polarity(q):
    V=[(1,x,y) for x in range(q) for y in range(q)]+[(0,1,x) for x in range(q)]+[(0,0,1)]
    return [{i for i,w in enumerate(V) if i!=j and sum(x*y for x,y in zip(v,w))%q==0} for j,v in enumerate(V)]

def remove_edge(G,u,v):
    F=list(map(set,G));F[u].remove(v);F[v].remove(u);return F

print(check([{1},{0,2},{1,3},{2,4},{3}]))
for q in (3,5,7,11):
    G=polarity(q)
    print(check(G))
    i,j=next((i,j) for i,j in combinations(range(len(G)),2) if j in G[i] and len(G[i])==len(G[j])==q+1)
    print(check(remove_edge(G,i,j)))
