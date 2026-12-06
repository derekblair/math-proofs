"""Cold independent graph checks for a final switched lift."""
import sys
from collections import deque
from pathlib import Path

def parse(path):
    it=iter(Path(path).read_text().splitlines())
    n,t,s=map(int,next(it).split())
    T=[tuple(map(int,next(it).split())) for _ in range(t)]
    S=[tuple(map(int,next(it).split())) for _ in range(s)]
    assert not list(it)
    return n,T,S

def evaluate(path):
    n,T,S=parse(path); E=T+[(u,v) for u,v,_ in S]
    P=[[] for _ in range(n)];A=[[] for _ in range(n)]
    assert len(set(tuple(sorted(e)) for e in E))==len(E)
    assert all(0<=u<n and 0<=v<n and u!=v for u,v in E)
    for u,v in T:P[u].append(v); P[v].append(u)
    for u,v in E:A[u].append(v); A[v].append(u)
    assert all(len(Q)==3 for Q in A)
    assert len(T)==n-1
    seen=[False]*n;depth=[0]*n;entry=[0]*n;exit=[0]*n;cnt=0
    queue=[(0,-1,False)]
    while queue:
        x,p,end=queue.pop()
        if end:exit[x]=cnt;continue
        assert not seen[x];seen[x]=True
        entry[x]=cnt;cnt+=1
        queue.append((x,p,True))
        if p>=0:depth[x]=depth[p]+1
        queue.extend((y,x,False) for y in P[x] if y!=p)
    assert cnt==n

    lab={u:t//4 for u,v,t in S}
    root=[n,n+1,n+2,n+3,n+4]
    G=[{} for _ in range(n+5)];N=dict.fromkeys(root,0)
    for u,v in T:
        a=n+lab[u] if u in lab else u
        b=n+lab[v] if v in lab else v
        G[a][b]=G[a].get(b,0)+1
        G[b][a]=G[b].get(a,0)+1
    for goal in root[1:]:
        H=list(map(dict,G))
        for _ in range(4):
            pre={root[0]:None};Q=deque([root[0]])
            while Q and goal not in pre:
                u=Q.popleft()
                for v,c in H[u].items():
                    if c and v not in pre:pre[v]=u;Q.append(v)
            assert goal in pre
            u=goal
            while pre[u] is not None:
                v=pre[u];H[v][u]-=1;H[u][v]+=1;u=v

    for u in range(1,n):
        I,J=entry[u],exit[u];two=0
        for a,b,_ in S:
            if (I<=entry[a]<J)!=(I<=entry[b]<J):two+=1
            if two>2:break
        assert two%2==0 or two>2
        assert two!=2 or J-I in (1,n-1)

    # Independent BFS from every graph vertex, no excluded-edge BFS.
    g=n
    for root0 in range(n):
        d={root0:0};p={root0:-1};Q=deque([root0])
        while Q:
            u=Q.popleft()
            if d[u]*2-1>=g:break
            for v in A[u]:
                if v not in d:d[v]=d[u]+1;p[v]=u;Q.append(v)
                elif p[u]!=v and p[v]!=u:
                    g=min(g,d[u]+d[v]+1)
    return g

if __name__=='__main__':
    g=evaluate(sys.argv[1]);assert g==int(sys.argv[2])
    print("independent minimum cycles, four terminal cut paths, every one-tree-edge split: PASS; girth",g)
