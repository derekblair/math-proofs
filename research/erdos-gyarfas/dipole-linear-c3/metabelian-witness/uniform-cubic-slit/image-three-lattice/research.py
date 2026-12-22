from collections import defaultdict,Counter
from functools import lru_cache
from itertools import combinations
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
import json
A=(1,0,0);B=(0,1,0);J=(0,0,1);MO=(0,0,3);Z=(0,0,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def can(cols):
    H=hermite_normal_form(Matrix(cols).T)
    return tuple(tuple(int(x) for x in H[:,j]) for j in range(H.cols))
def find(s,cols):
    ps=[(max(i for i,v in enumerate(c) if v),c) for c in cols][::-1]
    @lru_cache(None)
    def nf(a):
        x=list(a)
        for i,c in ps:
            q=x[i]//c[i]
            for h in range(i+1):x[h]-=q*c[h]
        return tuple(x)
    def N(x):return (s*x[0]+(s+1)*x[1])%3
    if any(N(c) for c in cols) or nf(J)==Z or any(nf(a) in {Z,nf(J),nf(neg(J))} for a in (A,B)):return None,nf
    @lru_cache(None)
    def nbr(t,x):
        if t in (0,2):
            y=add(add(x,(0,0,N(x))),A if t==0 else B)
            return tuple(set(((t+1,x),(t+1,nf(y)))+(((3,x),) if t==0 else ())))
        y=sub(x,A if t==1 else B);y=sub(y,(0,0,N(y)))
        return tuple(set(((t-1,x),(t-1,nf(y)))+(((0,x),) if t==3 else ())))
    starts=[Z]
    for i in (1,2):
        starts.append(next(nf((a,b,0)) for a in range(3) for b in range(3) if N((a,b,0))==i))
    for h in (4,8,16,32):
        for t in range(4):
            for x in starts:
                root=(t,x); endpoints=defaultdict(list)
                def dfs(path,used):
                    v=path[-1]
                    if len(path)==h//2+1:
                        for qs,qp in endpoints[v]:
                            if not qs.intersection(used):
                                return path + qp[-2:0:-1]
                        endpoints[v].append((used-{root,v},path[:]))
                        return
                    for u in sorted(nbr(*v)):
                        if u not in used:
                            path.append(u); used.add(u)
                            r=dfs(path,used)
                            used.remove(u);path.pop()
                            if r:return r
                P=dfs([root],{root})
                if P:
                    assert len(P)==h and len(set(P))==h
                    assert all(P[(i+1)%h] in nbr(*p) for i,p in enumerate(P))
                    return P,nf
    raise RuntimeError((s,cols))
def decision(s):
    graph={};sizes=Counter()
    def run(cols):
        if cols in graph:return
        path,nf=find(s,cols)
        if path is None:
            graph[cols]=None;return
        sizes[len(path)]+=1
        children=set()
        for (ta,a),(tb,b) in combinations(path,2):
            if ta!=tb:continue
            d=sub(a,b)
            assert nf(d)!=Z
            if (s*d[0]+(s+1)*d[1])%3:continue
            nxt=can(cols+(d,));assert nxt!=cols
            children.add(nxt)
        graph[cols]=(path,sorted(children))
        for c in sorted(children):run(c)
    run(can((MO,)))
    return graph,sizes
for s in range(3):
    G,S=decision(s)
    print('chart',s,len(G),S,'excluded',sum(x is None for x in G.values()),flush=True)
    with open(f'chart{s}.json','w') as o:json.dump([(k,v) for k,v in sorted(G.items())],o)
