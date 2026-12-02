#!/usr/bin/env python3
from itertools import combinations
from collections import deque
from random import Random
from math import comb
rng=Random(271415)
ELI=((0,2),(1,3),(1,2),(0,3))  # common in/out, c→z→d, d→z→c

def que(v):
    m=q=0
    for f in sorted(v,reverse=True):
        q=max(q,m+2*f)
        m+=f+1
    return q,m

def data(roles):
    qq,mm=zip(*(que(v) for v in roles))
    py=que(roles[0]+roles[2])[0]
    px=que(roles[1]+roles[3])[0]
    choices=lambda p,i,j:(p,max(qq[i],qq[j]+mm[i]),max(qq[j],qq[i]+mm[j]))
    su=choices(py,0,2); sw=choices(px,1,3)
    F=sum(map(sum,roles)); A=len(roles[0])+len(roles[2]); B=len(roles[1])+len(roles[3])
    T=2*(F+A+B)
    return qq,mm,su,sw,py,px,F,A,B,T

def reserve(caps,qq):
    # 0 origin; 1..4 categories; 5..8 roles; 9 sink.
    R=[[0]*10 for _ in range(10)]
    for i,(cap,roles) in enumerate(zip(caps,ELI)):
        R[0][1+i]=cap
        for j in roles: R[1+i][5+j]=cap
    for j,d in enumerate(qq): R[5+j][9]=d
    total=0
    while True:
        parent={0:None}; Q=deque([0])
        while Q and 9 not in parent:
            u=Q.popleft()
            for v,c in enumerate(R[u]):
                if c and v not in parent: parent[v]=u; Q.append(v)
        if 9 not in parent:break
        path=[]; v=9
        while v:
            u=parent[v]; path.append((u,v)); v=u
        aug=min(R[u][v] for u,v in path)
        for u,v in path: R[u][v]-=aug; R[v][u]+=aug
        total+=aug
    return ([[R[5+j][1+i] for j in range(4)] for i in range(4)]
            if total==sum(qq) else None)

def embed(roles,caps,qq):
    T=sum(caps); n=T+2
    # Explicit host, center indices 0,1 with 0→1.
    groups=[]; p=2
    A=[0]*n; A[0]=2
    for count,(i,j) in zip(caps,ELI):
        group=list(range(p,p+count)); groups.append(group); p+=count
        for z in group:
            if i%2: A[0]|=1<<z
            else: A[z]|=1
            if j%2: A[1]|=1<<z
            else: A[z]|=2
    for u,v in combinations(range(2,n),2):
        if rng.randrange(2):u,v=v,u
        A[u]|=1<<v
    members=[set(z for i,g in enumerate(groups) if role in ELI[i] for z in g)
         for role in range(4)]
    used={0,1}; assigned=[]
    def pack(jobs,res):
        for size,role in jobs:
            take=sorted(res[role]-used)
            assert len(take)>=2*size
            for root in take:
                leaf=[u for u in take if (A[root]>>u&1 if role%2==0 else A[u]>>root&1)]
                if len(leaf)>=size:break
            else:raise AssertionError('star averaging failed')
            center=role//2
            assert A[root]>>center&1 if role%2==0 else A[center]>>root&1
            for x in [root]+leaf[:size]:
                assert x not in used
                used.add(x)
            assigned.append((role,size))
    def queue(which,res):
        pack(sorted(((f,j) for j in which for f in roles[j]),reverse=True),res)
    alloc=reserve(caps,qq)
    if alloc is not None:
        res=[set() for j in range(4)]
        for g,row in zip(groups,alloc):
            for j,num in enumerate(row):
                res[j].update(g[:num]); g=g[num:]
        for j in range(4):queue([j],res)
        kind=0
    else:
        for i,j in ((0,2),(1,3)):
            union=members[i]|members[j]
            if len(union)<qq[i]+qq[j]:break
        else:raise AssertionError('non-same-sign Hall deficiency')
        queue((i,j),members)
        leftover=sorted(set(range(2,n))-union)
        assert not set(leftover)&used
        res=[set() for v in range(4)]
        for t in set(range(4))-{i,j}:
            res[t].update(leftover[:qq[t]]);leftover=leftover[qq[t]:]
            queue([t],res)
        kind=1
    assert sorted(assigned)==sorted((j,f) for j,s in enumerate(roles) for f in s)
    assert len(used)==2+sum(f+1 for r in roles for f in r)
    return kind

counts=[0,0]; checked=0
for _ in range(1600):
    roles=[tuple(rng.randrange(1,8) for _ in range(rng.randrange(5))) for j in range(4)]
    qq,mm,su,sw,py,px,F,A,B,T=data(roles)
    if A*B==0:continue
    U,W=py,px
    assert min(su)==py and min(sw)==px
    limit=T-max(qq[0]+qq[3],qq[1]+qq[2])
    points=sorted((0,T)+tuple(rng.randrange(T+1) for _ in range(3)))
    for caps in ([points[i+1]-points[i] for i in range(4)],
                 [T-W-1,W+1,0,0],[U+1,T-U-1,0,0]):
        e,f,l,r=caps
        if min(e+r,e+l+1)<U+1 or min(f+l+1,f+r)<W+1 or max(l,r)>limit:
            continue
        counts[embed(roles,caps,qq)]+=1
        checked+=1

def lhs(T,k,R):
    H=lambda j:j*j//4
    return (T+2-k)*H(k)+k*H(k-1)+H(k)*(R-1)

for j in list(range(1,1001))+[10000]:
    roles=[(),(30*j,18*j,14*j)+(1,)*j,(8*j+1,),(28*j,10*j)]
    qq,mm,su,sw,py,px,F,A,B,T=data(roles)
    U,W=py,px; R0=T-U-W;Rc=T-max(qq[0]+qq[3],qq[1]+qq[2])
    assert (U,W,F,A,B,T,R0,Rc)==(16*j+2,110*j+4,109*j+1,1,j+5,220*j+14,94*j+8,128*j+10)
    assert min(F+A-U,F+B-W)==2
    assert 6*(2*Rc+1)-lhs(T,4,R0)==280*j+42
    assert min(lhs(T,k,R0)-comb(k,2)*(2*R0+1) for k in range(2,5))>=0
print('explicit labeled synthetic-host embeddings, Hall / aggregate repair:',counts)
print('symbolic all-order family checked at',1001,'parameters')
