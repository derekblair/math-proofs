from collections import Counter,deque
from itertools import combinations,product
import json

ABSENT={(0,1),(0,2),(1,3),(2,3),(4,5)}
E=[x for x in combinations(range(6),2) if x not in ABSENT]
CORE=[(0,6),(1,7),(2,6),(6,7),(3,9),(7,8),(4,8),(8,9),(5,9)]
GROUPS=((0,4),(1,9),(2,8),(5,6))
G=[[] for _ in range(10)]
label={}
tags={0:3,1:7}
def node():
    i=len(G);G.append([]);return i
def edge(a,b):
    G[a].append(b);G[b].append(a)
for a,b in CORE:
    if (a,b)!=(0,6):edge(a,b);continue
    p=a
    for m in (0,1,2,3):
        u=node();v=node();edge(p,u);edge(u,v);label[v]=m;p=u
    edge(p,b)
for g,(a,b) in enumerate(GROUPS,2):
    u,v=node(),node();edge(g,u);edge(g,v);tags[u]=a;tags[v]=b
with open("FIXTURE.txt") as f:
    rec=[tuple(map(int,l.split())) for l in f]
edges=[(a,b) for a,E in enumerate(G) for b in sorted(E) if a<b]
assert rec==[(len(G),len(tags),len(label))]+edges+sorted(tags.items())+sorted(label.items())
assert set(tags.values())==set(range(10))
assert all(len(G[u])==(1 if u in tags or u in label else 3) for u in range(len(G)))

def col(a,b,c):
    return ((c<<(2*a))^(c<<(2*b)))&1023
def actual_load(i,c):
    a,b=E[i];u,v=[h for h in (1,2,3) if h!=c]
    return ((u<<(2*a))^(v<<(2*b)))&1023
def mod(c,m):
    return (c<<(2*m))&1023

H=[0]*10; A={}; stat=Counter(); achieved=set();zero=None
def crawl(u,p,c,partial):
    A[tuple(sorted((u,p)))]=c
    if u in tags:
        H[tags[u]]=c;yield partial;return
    if u in label:
        yield partial^mod(c,label[u]);return
    x,y=[v for v in G[u] if v!=p]
    for a in (1,2,3):
        if a==c:continue
        for t in crawl(x,u,a,partial):yield from crawl(y,u,c^a,t)
for q in (1,2,3):
    root=0;H[tags[root]]=q
    for y in crawl(G[root][0],root,q,0):
        base=y
        R={0:0}
        for i,(a,b) in enumerate(E):
            c=H[i];base^=actual_load(i,c)
            u=col(a,b,c)
            R.update({w^u:s^(1<<i) for w,s in R.items()})
        stat[len(R).bit_length()-1]+=1
        if base in R and zero is None:zero=(dict(A),tuple(H),R[base])
        achieved|={w^base for w in R}
total=sum(stat.values())
assert total==12288
print('literal collapsed-core hue trials',total,'rank histogram',dict(sorted(stat.items())),'actual balanced loads',len(achieved),'zero',(0 in achieved))
assert max(stat)<10 and len(achieved)==1024

# Expand the ten literal cherries. The four ordinary added leaves remain.
SZ=len(G)
for leaf,i in tags.items():
    for m in E[i]:
        u=node();edge(leaf,u);label[u]=m
cutcounts=Counter()
for S in range(1,32):
    # Binary projection to two supervertices, keeping all physical parallel arcs.
    fibers={u: (1 if S>>m&1 else 0) for u,m in label.items()}
    W={0:{},1:{}}
    for u in range(len(G)):
        for v in G[u]:
            if v<=u:continue
            a,b=fibers.get(u,u+2),fibers.get(v,v+2)
            if a==b:continue
            W.setdefault(a,{})[b]=W.get(a,{}).get(b,0)+1
            W.setdefault(b,{})[a]=W.get(b,{}).get(a,0)+1
    f=0
    while True:
        q=deque([0]);prev={0:None}
        while q and 1 not in prev:
            a=q.popleft()
            for b,k in W[a].items():
                if k and b not in prev:prev[b]=a;q.append(b)
        if 1 not in prev:break
        f+=1;b=1
        while b!=0:
            a=prev[b];W[a][b]-=1;W[b][a]+=1;b=a
    cutcounts[f]+=1
assert min(cutcounts)==4 and len(G)==46
print('vertices',len(G),'mincut histogram',dict(sorted(cutcounts.items())))
# Check explicit zero full physical assignment independently of the span counter.
core,H,mask=zero
for u,i in tags.items():
    a,b=[v for v in G[u] if v>=SZ]
    t=[h for h in (1,2,3) if h!=H[i]]
    if mask>>i&1:t.reverse()
    core[tuple(sorted((u,a)))]=t[0];core[tuple(sorted((u,b)))]=t[1]
mark=[0]*6
for u,vv in enumerate(G):
    q=0
    for v in vv:
        t=core[tuple(sorted((u,v)))];assert t!=0;q^=t
    if u in label:mark[label[u]]^=q
    else:assert not q
assert mark==[0]*6
print('explicit zero full graph assignment verified')
