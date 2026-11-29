from collections import Counter, deque

def distances(g,u,r,blocked=None):
    d={u:0}; q=deque([u])
    while q:
        a=q.popleft()
        if d[a]==r: continue
        for b in g[a]:
            if b not in d and (blocked is None or (min(a,b),max(a,b))!=blocked):
                d[b]=d[a]+1; q.append(b)
    return d

def shortest_matching(g,m,R):
    best=R+1; out=None
    for x,y in sorted(m):
        d=distances(g,x,best-2,(x,y)).get(y)
        if d is not None and d+1<best:
            best=d+1;out=(x,y)
            if best==3:break
    return out,best

def add(g,a,b):
    assert a!=b and b not in g[a];g[a].add(b);g[b].add(a)
def rem(g,a,b):
    g[a].remove(b);g[b].remove(a)
def edge(a,b):
    return min(a,b),max(a,b)

n=1024
R=8
g=[set() for _ in range(n)]
for i in range(n):add(g,i,(i+1)%n)
m={(i,i+n//2) for i in range(n//2)}
for x,y in m:add(g,x,y)
switches=0
while True:
    bad,length=shortest_matching(g,m,R+1)
    if bad is None:break
    a,b=bad
    close=set(distances(g,a,R+1))|set(distances(g,b,R+1))
    c,d=next((c,d) for c,d in sorted(m) if c not in close and d not in close)
    rem(g,a,b);rem(g,c,d);m.remove(bad);m.remove((c,d))
    for x,y in [(a,c),(b,d)]:add(g,x,y);m.add(edge(x,y))
    switches+=1
    assert switches<2000
chosen=[]
for a,b in sorted(m):
    if all(not ({a,b}&(set(distances(g,c,R))|set(distances(g,d,R)))) for c,d in chosen):
        chosen.append((a,b))
    if len(chosen)==3:break
assert len(chosen)==3
poles=[v for e in chosen for v in e]
for a,b in chosen:rem(g,a,b)
assert all(y not in distances(g,x,R) for i,x in enumerate(poles) for y in poles[i+1:])
g.extend(set() for _ in poles)
for i,p in enumerate(poles):add(g,n+i,p);add(g,n+i,n+(i+1)%len(poles))
assert all(len(ns)==3 for ns in g)

def capped_cycles(g,R):
    counts=Counter()
    def dfs(root,v,path,seen):
        for w in g[v]:
            if w==root and len(path)>=3 and path[1]<path[-1]:counts[len(path)]+=1
            if len(path)<R and w>root and w not in seen:dfs(root,w,path+[w],seen|{w})
    for r in range(len(g)):dfs(r,r,[r],{r})
    return counts
assert capped_cycles(g,R)=={6:1}
import sys
sys.setrecursionlimit(4*len(g))
edges=[(x,y) for x,ns in enumerate(g) for y in ns if x<y]
def bridge_free_except(skip):
    d=[-1]*len(g); k=0
    def dfs(v,p):
        nonlocal k
        d[v]=lo=k;k+=1
        for w in g[v]:
            if w==p or edge(v,w)==skip:continue
            if d[w]<0:
                sub=dfs(w,v)
                assert sub<=d[v]
                lo=min(lo,sub)
            else:lo=min(lo,d[w])
        return lo
    dfs(0,-1)
    assert k==len(g)
for e in edges:bridge_free_except(e)
print('vertices',len(g),'switches',switches,'removed edges',chosen,'cycle census',dict(capped_cycles(g,R)),'3-edge-connected')
