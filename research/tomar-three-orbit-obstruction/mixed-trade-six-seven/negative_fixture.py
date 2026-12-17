from itertools import combinations
from collections import deque
from residual import blocks,edge,r,validate

def negative_fixture(L,all_disjoint,W):
    """Fill each independent color-pair degree requirement by integer max flow."""
    E={edge(a,b) for k,C in W.items() if k in L for row in C for a,b in combinations(row,2)}
    for c,d in combinations(range(13),2):
        k=r(L,c,d)
        if not k:continue
        A,B=blocks(c),blocks(d); s,t=-1,-2
        q={(s,a):k-sum(edge(a,b) in E for b in B) for a in A}
        q.update({(b,t):k-sum(edge(a,b) in E for a in A) for b in B})
        assert min(q.values())>=0
        need=sum(q[s,a] for a in A)
        AB=[(a,b) for a in A for b in B if edge(a,b) in all_disjoint-E]
        q.update({(a,b):1 for a,b in AB})
        N={v:[] for v in A+B+(s,t)}
        for x,y in list(q):
            q[y,x]=0
            N[x].append(y); N[y].append(x)
        for _ in range(need):
            prev={s:None}; Q=deque([s])
            while Q and t not in prev:
                u=Q.popleft()
                for v in N[u]:
                    if v not in prev and q[u,v]:
                        prev[v]=u; Q.append(v)
            assert t in prev
            v=t
            while (u:=prev[v]) is not None:
                q[u,v]-=1; q[v,u]+=1; v=u
        E.update(edge(a,b) for a,b in AB if q[b,a])
    assert validate(L,E)
    return E
