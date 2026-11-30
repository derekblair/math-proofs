#!/usr/bin/env python3
"""Independent producer: no imports of primary search or translation of domains."""
from collections import defaultdict
from itertools import combinations
P=11
edges=[(u,v) for v in range(12) for u in range(v)]
idx={e:k for k,e in enumerate(edges)}
reps=[
 ((1,2),(3,6),(4,8),(5,10),(7,9)),
 ((1,2),(3,8),(4,6),(5,9),(7,10)),
 ((1,3),(2,5),(4,9),(6,10),(7,8)),
 ((1,7),(2,5),(3,10),(4,6),(8,9)),
 ((1,10),(2,9),(3,8),(4,7),(5,6)),
]

def colors_and_covers(j,S):
    C=[[tuple(sorted(((u+t)%11,(v+t)%11)))for u,v in S]+[(t,11)]
       for t in range(11)]
    assert sorted(e for block in C for e in block)==sorted(edges)
    M=[[(u,v,1<<idx[u,v])for u,v in block if j not in (u,v)]for block in C]
    F=[]
    deg=[0]*12
    def choose(i,z):
        if i==11:
            assert deg[j]==0 and all(d==2 for t,d in enumerate(deg)if t!=j)
            F.append(z)
            return
        for u,v,t in M[i]:
            if deg[u]<2 and deg[v]<2:
                deg[u]+=1;deg[v]+=1
                choose(i+1,z|t)
                deg[u]-=1;deg[v]-=1
    choose(0,0)
    assert len(F)==len(set(F))
    E=sum(1<<i for i,e in enumerate(edges)if j not in e)
    byedge=defaultdict(list)
    for f in F:
        for i in range(66):
            if f>>i&1:byedge[1<<i].append(f)
    G=[]
    def choose_cover(z,V):
        if not z:
            G.append(tuple(V))
            return
        for f in byedge[z&-z]:
            if z&f==f:choose_cover(z^f,V+[f])
    choose_cover(E,[])
    assert len(G)==len({tuple(sorted(g))for g in G})
    return F,G

def pair_ok(G,H):
    seen=0
    for x in G:
        hit=0
        for i,y in enumerate(H):
            ij=(x&y).bit_count()
            if ij==1:hit|=1<<i
            elif ij!=2:return False
        if hit.bit_count()!=1 or seen&hit:return False
        seen|=hit
    return True

def join(G,H):
    # Trust no pair links from the primary implementation.
    D=defaultdict(list)
    count=0
    for g in G:
        for h in H:
            if pair_ok(g,h):
                D[g].append(h)
                count+=1
    return D,count

for k,S in enumerate(reps):
    (f0,G),(f1,H),(f2,I)=[colors_and_covers(j,S) for j in range(3)]
    assert (len(f0),len(G))==(len(f1),len(H))==(len(f2),len(I))
    L,n=join(G,H)
    N,m=join(H,I)
    assert n==m
    paths=[(g,h,i)for g,hs in L.items()for h in hs for i in N.get(h,[])]
    ok=sum(pair_ok(g,i)for g,_,i in paths)
    assert ok==0
    print(k,len(f0),len(G),n,len(paths),ok)
