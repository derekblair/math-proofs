from itertools import product
from collections import Counter
L,R=4,4
V=list(range(L+R))
E=list(product(range(L),range(L,L+R)))
a,b,c=0,1,L
def pathlengths(G, x, y):
    def visit(at, used):
        if at==y:
            yield len(used)-1
        else:
            for w in G[at]-used:
                yield from visit(w, used|{w})
    return Counter(visit(x,{x}))
def add(G,u,v):
    assert u!=v and v not in G[u] and u not in G[v]
    G[u].add(v);G[v].add(u)
def delete(G,u):
    H=[r.copy() for r in G]
    for w in H[u]:H[w].remove(u)
    H[u].clear()
    return H

stats=Counter()
for mask in range(1<<len(E)):
    G=[set() for _ in V]
    for i,(x,y) in enumerate(E):
        if mask>>i&1: add(G,x,y)
    ports={a,b,c}
    if any(len(G[v])!=2 for v in ports):continue
    if any(len(row&ports)>1 for row in G):continue
    H=delete(G,a)
    for x in G[a]-{c}:assert x not in G[b]
    if c in G[a]:
        y,=G[a]-{c};assert c not in G[b]
        repairs=[(c,c,y)]
    else:
        S={*G[a],c}
        repairs=[]
        for t in sorted(S):
            if t not in H[b]:
                y,z=sorted(S-{t})
                repairs.append((t,y,z))
    for t,y,z in repairs:
        W=[r.copy() for r in H]
        add(W,y,z)
        # Each curve closed by the *new* cross-edge b--t is an
        # even cycle exactly when the remaining path has odd length.
        old=pathlengths(H,b,t)
        charged=pathlengths(W,b,t)
        assert {k:v for k,v in charged.items() if k%2}=={k:v for k,v in old.items() if k%2}
        add(W,b,t)
        assert all(len(W[v])>=3 for v in {b,c})
        assert all(len(W[v])==len(G[v]) for v in G[a]-{c})
        assert all(len(W[v])==len(G[v]) for v in set(V)-G[a]-ports)
        stats['adjacent ac' if c in G[a] else 'nonadjacent ac']+=1
        stats['even appearances']+=sum(v for k,v in old.items() if k%2)
print(dict(stats))
