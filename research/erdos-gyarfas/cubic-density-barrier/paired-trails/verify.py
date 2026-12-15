#!/usr/bin/env python3
from itertools import combinations
from random import Random

def norm(a,b): return (min(a,b),max(a,b))
def edge(a,b): return 1 << a | 1 << b

def graph(n, edges, pairs):
    m=len(edges); adj=[set() for _ in range(n+m)]
    def add(x,y):
        assert x!=y and y not in adj[x]
        adj[x].add(y); adj[y].add(x)
    for e,(a,b) in enumerate(edges):
        add(a,n+e);add(b,n+e)
    mark={}
    for h,i,j in pairs:
        assert h in edges[i] and h in edges[j]
        assert i not in mark and j not in mark
        mark[i]=(h,j);mark[j]=(h,i);add(n+i,n+j)
    return adj,mark

def actual_spectrum(adj):
    ans=set()
    for r in range(len(adj)):
        def dfs(u,seen,d):
            if d>=3 and r in adj[u]:
                ans.add(d)
            for v in adj[u]:
                if v>r and not ((seen>>v)&1):
                    dfs(v,seen|(1<<v),d+1)
        dfs(r,1<<r,1)
    return ans

def windows(n,edges,mark,simple_only=False):
    adj=[[] for _ in range(n)]
    for i,(a,b) in enumerate(edges):
        adj[a].append((b,i));adj[b].append((a,i))
    ans={3} if mark else set()
    for r in range(n):
        def dfs(v,H,E,mask):
            if v==r and E:
                turn=[[] for _ in range(n)]
                for i,h in enumerate(H[:-1]):
                    l,s=E[i-1],E[i]
                    turn[h].append((l,s,mark.get(l)==(h,s)))
                if all(sum(not x[2] for x in w)<=1 for w in turn):
                    P=sum(x[2] for w in turn for x in w)
                    f=sum(bool(w) and all(x[2] for x in w) for w in turn)
                    q=sum(j in mark and mark[j][0]==h and not ((mask>>mark[j][1])&1)
                          for h,w in enumerate(turn) for a,b,p in w if not p for j in (a,b))
                    ans.update(range(2*len(E)-P,2*len(E)-P+f+q+1))
                if simple_only:
                    return
            for w,e in adj[v]:
                if w>=r and not ((mask>>e)&1) and (not simple_only or w==r or w not in H):
                    dfs(w,H+[w],E+[e],mask|(1<<e))
        dfs(r,[r],[],0)
    return ans

def check(n,edges,pairs):
    adj,mark=graph(n,edges,pairs)
    got=actual_spectrum(adj); want=windows(n,edges,mark)
    assert got==want,(n,edges,pairs,got,want)
    return adj,mark,got

def literal(adj,w):
    assert len(set(w))==len(w)
    assert all(b in adj[a] for a,b in zip(w,w[1:]+w[:1]))

def named(n,E,T,proofs):
    edges=list(map(lambda x:norm(*x),E))
    def e(a,b): return edges.index(norm(a,b))
    P=[(h,e(h,a),e(h,b)) for h,a,b in T]
    adj,mark,all_lengths=check(n,edges,P)
    for w in proofs:
        literal(adj,[x if isinstance(x,int) else n+e(*x) for x in w])
    return windows(n,edges,mark,True),all_lengths

simple,all_lengths=named(7,[(i,(i+1)%6) for i in range(6)]+[(3,6)],
    [(0,1,5),(3,2,6)],
    [[(5,0),(0,1),1,(1,2),2,(2,3),(3,6),3,(3,4),4,(4,5),5]])
assert {11,12,13}<=all_lengths
print('Simultaneous shorten+lengthen actual simple C12 checked; all lengths',sorted(all_lengths))
simple,all_lengths=named(8,[(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,6),(6,7),(7,0)],
    [(0,1,3),(5,4,6)],
    [[0,(0,2),2,(2,1),1,(1,0),(0,3),3,(3,4),4,(4,5),(5,6),6,(6,7),7,(7,0)]])
assert not ({4,8,16,32} & simple) and 16 in all_lengths
print('Figure-eight actual simple C16 checked; simple-M windows',sorted(simple),'all lengths',sorted(all_lengths))

rng=Random(7608329301469)
for trial in range(500):
    n=rng.randrange(3,8)
    possible=list(combinations(range(n),2));rng.shuffle(possible)
    edges=[];degree=[0]*n
    for a,b in possible:
        if len(edges)<11 and degree[a]<4 and degree[b]<4 and rng.randrange(3):
            edges.append((a,b));degree[a]+=1;degree[b]+=1
    used=set();pairs=[];order=list(range(n));rng.shuffle(order)
    for h in order:
        around=[i for i,e in enumerate(edges) if h in e and i not in used];rng.shuffle(around)
        while len(around)>=2 and rng.randrange(3):
            i,j=around[:2];around=around[2:]
            pairs.append((h,i,j));used.update((i,j))
    check(n,edges,pairs)
print('500 deterministic controls: actual and all admissible trail spectra agree exactly')
