#!/usr/bin/env python3
from collections import Counter, deque
from itertools import combinations
# Restate the independent robust five-mark path fixture used for cherry edits.
marks=range(18,23)
word=(20,21,22,18,20,21,22,19)*2
shaft=[(i,i+1) for i in range(17)]
ports=[(0,18),(0,19),*enumerate(word,1),(17,18),(17,19)]
m=len(ports)
def edge(u,v):return tuple(sorted((u,v)))
T0=shaft+[(u,18+i) for i,(u,a) in enumerate(ports)]
assert len(T0)==37
assert all(a!=b for a,b in [(18,19),(18,19)])
T=list(T0)
for i in range(m):
    T+= [(18+i,38+2*i),(18+i,39+2*i)]
cycles=[]
for a in marks:
    idx=[i for i,(_,b) in enumerate(ports) if a==b]
    cycles.append([38+2*i for i in idx]+[39+2*i for i in idx])
S=[edge(x,y) for C in cycles for x,y in zip(C,C[1:]+C[:1])]
E=list(map(lambda e:edge(*e),T))+S
V=range(78)
assert len(E)==117 and len(set(E))==117
assert set(Counter(v for e in E for v in e).values())=={3}
adj=[[] for v in V]
for e,(u,v) in enumerate(E):
    adj[u].append((v,e));adj[v].append((u,e))
def components(banned):
    visited=0;out=[]
    for v in V:
        if visited>>v&1:continue
        q=[v];visited|=1<<v;twice=0
        for w in q:
            for u,e in adj[w]:
                if e in banned:continue
                twice+=1
                if not (visited>>u&1):visited|=1<<u;q.append(u)
        out.append((len(q),twice//2))
    return out
girth=100
for e,(u,v) in enumerate(E):
    d={u:0};Q=[u]
    for x in Q:
        for y,i in adj[x]:
            if i!=e and y not in d:d[y]=d[x]+1;Q.append(y)
    if v in d:girth=min(girth,d[v]+1)
assert girth==6
count=0
for k in range(4):
    for cut in combinations(range(len(E)),k):
        cs=components(set(cut));count+=1
        assert sum(e>=v for v,e in cs)<=1,(cut,cs)
# Direct coloring search on the old path; first edge normalized to 1.
def old_flow(i,c,flux,sol):
    a=18
    if i==17:
        other=[x for x in (1,2,3) if x!=c]
        for d,e in (other,other[::-1]):
            z=flux.copy();z[18]^=d;z[19]^=e
            if not any(z.values()):
                return sol+[d,e]
        return None
    assert i>0
    for nxt in (1,2,3):
        if nxt==c:continue
        z=flux.copy(); pendant=c^nxt;z[word[i-1]]^=pendant
        got=old_flow(i+1,nxt,z,sol+[(nxt,pendant)])
        if got is not None:return got
    return None
x=None
for d,e in ((2,3),(3,2)):
    F={a:0 for a in marks}; F[18]=d;F[19]=e
    x=old_flow(1,1,F,[(d,e)])
    if x:break
assert x
stem=[1]+[u for u,v in x[1:-2]]
pend=[*x[0],*(v for u,v in x[1:-2]),*x[-2:]]
assert len(stem)==17 and len(pend)==20
flow=list(stem)+list(pend)
for c in pend:
    flow.extend(u for u in (1,2,3) if u!=c)
M={v:100+a for a,C in zip(marks,cycles) for v in C}
def quotient(flows,tree,mark):
    Q=Counter()
    for c,(u,v) in zip(flows,tree,strict=True):
        assert c in (1,2,3)
        Q[mark.get(u,u)]^=c;Q[mark.get(v,v)]^=c
    return Q
assert not any(quotient(flow,T,M).values())
assert all(flow[37+2*i]^flow[38+2*i]==pend[i] for i in range(m))
assert not any(quotient(stem+pend,T0,{18+i:100+a for i,(_,a) in enumerate(ports)}).values())
print("physical order",len(V),"edges",len(E),"girth",girth,"cuts checked",count)
print("no cyclic split on <=3 edges; literal quotient lift and projection balanced")
print("tree order limit",2*2324+2)
