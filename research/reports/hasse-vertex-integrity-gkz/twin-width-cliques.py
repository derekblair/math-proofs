#!/usr/bin/env python3
"""Exact clique numbers on a supplied contraction sequence."""
from itertools import combinations


import random


def key(A):
    return tuple(sorted(A.items()))


def label(x,y):
    return (x,y) if x<y else (y,x)


def connected(root,R,k):
    """Red-connected supports that contain the new part."""
    layer={(root,)}
    for n in range(1,k+1):
        yield from layer
        if n<k:
            layer={tuple(sorted((*u,x))) for u in layer for i in u
                   for x in R[i] if x not in u}


def compositions(total,n):
    if not n:
        if total==0:yield ()
        return
    for h in range(1,total-n+2):
        for s in compositions(total-h,n-1):
            yield (h,)+s


def all_cliques(n,edges,merges,K):
    if not n:return (1,)+(0,)*K
    pairs={label(u,v):1 for u,v in edges}
    P=set(range(n))
    red={u:set() for u in P}
    F={((u,1),):1 for u in P} if K else {}

    def old_count(A):
        unseen=set(A)
        components=[]
        while unseen:
            x=unseen.pop()
            part={x}
            todo=[x]
            for v in todo:
                for y in red[v]&unseen:
                    todo.append(y);part.add(y)
                unseen-=part
            components.append(part)
        for i,U in enumerate(components):
            for V in components[:i]:
                if any(pairs.get(label(x,y),0)!=1 for x in U for y in V):
                    return 0
        count=1
        for C in components:
            count*=F.get(key({z:A[z] for z in C}),0)
        return count

    for w,(u,v) in enumerate(merges,start=n):
        if u==v or min(u,v)<0 or u not in P or v not in P:
            raise ValueError("invalid contraction sequence")
        Q=P-{u,v}
        newred={x:red[x]-{u,v} for x in Q}
        newred[w]=set()
        for x in Q:
            a=pairs.get(label(x,u),0)
            b=pairs.get(label(x,v),0)
            c=a if a==b else 2
            if c==2:
                newred[w].add(x)
                newred[x].add(w)
        current={}
        for S in connected(w,newred,K):
            for size in range(len(S),K+1):
                for parts in compositions(size,len(S)):
                    A=dict(zip(S,parts))
                    h=A.pop(w)
                    total=0
                    for i in range(h+1):
                        X=dict(A)
                        if i:X[u]=i
                        if h-i:X[v]=h-i
                        total+=old_count(X)
                    current[key(A|{w:h})]=total
        for x in Q:
            a=pairs.get(label(x,u),0);b=pairs.get(label(x,v),0)
            c=a if a==b else 2
            if c:pairs[label(x,w)]=c
        red=newred
        P=Q|{w}
        F.update(current)
    if len(P)!=1:raise ValueError("incomplete contraction sequence")
    w=next(iter(P))
    return (1,)+tuple(F.get(((w,h),),0) for h in range(1,K+1))


def random_sequence(n,rng):
    S=list(range(n));O=[]
    for i in range(n,2*n-1):
        u,v=rng.sample(S,2)
        S.remove(u);S.remove(v);S.append(i)
        O.append((u,v))
    return O


def oracle(n,E,k):
    return tuple(sum(all(label(x,y) in E for x,y in combinations(S,2))
                      for S in combinations(range(n),i)) for i in range(k+1))


def replay():
    rng=random.Random(324343)
    tests=0
    for n in range(1,9):
        for q in range(28):
            E={e for e in combinations(range(n),2) if rng.randrange(4)<q%4}
            S=random_sequence(n,rng)
            K=min(6,n+1)
            assert all_cliques(n,E,S,K)==oracle(n,E,K)
            tests+=1
    # For an order DAG, the clique histogram of the incomparability
    # graph is the antichain histogram and counts ideals after summing.
    pts=0
    for n in range(2,8):
        for _ in range(18):
            pred=[sum(1<<j for j in range(i) if rng.randrange(3)==0)
                  for i in range(n)]
            for i in range(n):
                for j in range(i):
                    if pred[i]>>j&1:pred[i]|=pred[j]
            E={(u,v) for u,v in combinations(range(n),2) if not pred[v]>>u&1}
            hist=all_cliques(n,E,random_sequence(n,rng),n)
            ideals=sum(all(not (I>>i&1) or pred[i]&I==pred[i]
                           for i in range(n)) for I in range(1<<n))
            assert sum(hist)==ideals
            pts+=1
    print(tests,"exact clique histograms;",pts,"antichain/ideal cases")

if __name__=="__main__":
    replay()
