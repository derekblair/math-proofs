#!/usr/bin/env python3
from collections import defaultdict
from random import Random
r=Random(22061202)
for n in range(3,11):
    best={}
    for t in range(80):
        P=[r.randrange(n) for _ in range(n-2)] if t>=2 else [0]*(n-2) if t==0 else list(range(1,n-1))
        d=[1+P.count(i) for i in range(n)]; E=[]
        for v in P:
            u=d.index(1); E.append((u,v));d[u]-=1;d[v]-=1
        E.append(tuple(i for i in range(n) if d[i]==1))
        degrees=[0]*n
        for u,v in E:degrees[u]+=1;degrees[v]+=1
        k=[0]*n
        for u,v in E:
            if degrees[u]==1:k[v]+=1
            if degrees[v]==1:k[u]+=1
        L=sum(k)
        sig=(L,tuple(sorted(i for i in k if i)))
        best.setdefault(sig,E)
    P=defaultdict(list)
    for (L,s),E in sorted(best.items()):P[L].append((s,E))
    for L,Q in sorted(P.items()):
        for j in sorted({0,len(Q)-1}):
            s,E=Q[j]
            E=[(u,v) if r.randrange(2) else (v,u) for u,v in E];r.shuffle(E)
            for goal in (0,1,3):
                print(n, f'small-{n}-{L}-{j}-g{goal}',n+L-1+goal,*(x for e in E for x in e))
