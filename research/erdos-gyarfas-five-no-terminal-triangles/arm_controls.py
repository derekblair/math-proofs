from itertools import combinations
from random import Random
rng=Random(20261202)
def path(g,a,b):
    stack=[(a,(a,))]
    while stack:
        x,p=stack.pop()
        if x==b:
            yield len(p)-1
            continue
        for y in g[x]-set(p):
            stack.append((y,p+(y,)))
def newer(G,a,t,u):
    Q={x: G[x]-{a} for x in G if x!=a}
    assert t not in Q[u]
    before=set(path(Q,u,t))
    low=[x for x in Q if len(Q[x])==2 and x not in {u,t}]
    assert len(low)<=1
    Q[u].add(t);Q[t].add(u)
    repaired={len(q) for q in Q.values()}
    assert min(repaired)==(2 if low else 3) or (not low and min(repaired)>=3)
    observed={p+1 for p in path(Q,u,t) if p!=1}
    assert observed=={p+1 for p in before}
    B={x:G[x]-({a} if x!=a else set()) for x in G}
    for x in list(B[a]):
        if x!=u:
            B[a].remove(x)
    B[u].add(a)
    assert set(path(B,a,t))==observed
    if low:
        z=low[0];maps=[{x:(x,j if x!=z else 0) for x in Q} for j in (0,1)]
        R={m[x]:set() for m in maps for x in Q}
        for j,m in enumerate(maps):
            for x,ne in Q.items():
                R[m[x]].update(m[y] for y in ne)
        assert len(R)==2*len(Q)-1 and min(map(len,R.values()))>=3
        one,zero=maps[1],maps[0]
        assert set(path(R,one[u],one[t]))==set(path(Q,u,t))
        assert set(path(R,zero[u],zero[t]))==set(path(Q,u,t))
    return bool(low)
N=direct=double=0
for n in range(7,11):
    for _ in range(180):
        G={i:set() for i in range(n)}
        for i,j in [(0,2),(0,3),(1,4),(1,5)]+[p for p in combinations(range(2,n),2) if rng.random()<.53]:
            G[i].add(j);G[j].add(i)
        if any(len(G[i])<3 for i in range(2,n)):continue
        for a,t in ((0,1),(1,0)):
            for u in G[a]:
                val=newer(G,a,t,u); N+=1
                double+=int(val);direct+=int(not val)
assert direct and double and N==direct+double
print(N,'literal arm repairs,',direct,'direct and',double,'doubled; exact path identities')
