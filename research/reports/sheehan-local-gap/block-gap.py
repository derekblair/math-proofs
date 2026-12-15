#!/usr/bin/env python3
"""Independent exact checks for the two-copy exchange radius separation."""
from itertools import combinations
from collections import Counter
from sys import argv

BASE=(-1,0)

def c_edges(m):
    return {(i,(i+r)%m) for i in range(m) for r in BASE}

def allowed(i,m):
    if i==0:return (-1,0,1)
    if i==m-1:return (-1,0,2,3)
    return (-1,0,1,2)

def block_edges(m):
    return {(i,(i+r)%m) for i in range(m) for r in allowed(i,m)}

def is_cycle(m,X):
    E=[[] for _ in range(2*m)]
    for i,j in X:
        E[i].append(m+j); E[m+j].append(i)
    if any(len(x)!=2 for x in E):return False
    cur,prev=E[0][0],0
    count=1
    while cur!=0:
        nxt=E[cur][0] if E[cur][1]==prev else E[cur][1]
        prev,cur=cur,nxt
        count+=1
    return count==2*m

def witness(m):
    k=(m-1)//2
    pos=m-1
    red=[-1]+[0]*(k-1)
    if m%2==0:
        blue=[3]+[2]*(k-1)
    else:
        blue=[2]*k
        # Relative visits below; rotate so L0 is not changed.
        idx=0
        used=set()
        for j in range(k):
            used.add(idx)
            idx+=blue[j]-red[(j+1)%k]
        assert idx==m
        pos=(-next(i for i in range(m) if i not in used))%m
    end=pos+m
    A=set();D=set()
    for j in range(k):
        q=pos+blue[j]
        r=q-red[(j+1)%k]
        A.add((pos%m,q%m)); D.add((r%m,q%m))
        pos=r
    assert pos==end
    E=(c_edges(m)-D)|A
    assert len(A)==len(D)==k and (0,0) in E
    assert E <= block_edges(m) and is_cycle(m,E)
    return E

def brute(m):
    choices=[tuple(combinations(forced,2)) for i in range(m)
        if (forced:=allowed(i,m))]
    choices[0]=tuple((a,b) for a,b in choices[0] if 0 in (a,b))
    last=[max(i for i in range(m) if (i,j) in block_edges(m)) for j in range(m)]
    dying=[[j for j in range(m) if last[j]==i] for i in range(m)]
    deg=[0]*m
    es=[]
    hist=Counter()
    def go(i,k):
        if i==m:
            if is_cycle(m,es):hist[k]+=1
            return
        for a,b in choices[i]:
            x,y=(i+a)%m,(i+b)%m
            if deg[x]==2 or deg[y]==2:continue
            deg[x]+=1;deg[y]+=1
            if all(deg[j]==2 for j in dying[i]):
                es.extend(((i,x),(i,y)));go(i+1,k+(a>0)+(b>0));del es[-2:]
            deg[x]-=1;deg[y]-=1
    go(0,0)
    assert hist[0]==1 and min(k for k in hist if k)==(m-1)//2
    k=(m-1)//2
    assert hist[k]==(k if m%2==0 else k*k+1+(k%2))
    return m,sum(hist.values()),k,hist[k]

if __name__=="__main__":
    for m in range(6,1025):
        E=witness(m)
        n=2*m
        P=c_edges(m)
        B=block_edges(m)
        seam={(0,m),(m,0)}
        left=lambda edges:edges
        right=lambda edges:{(i+m,j+m) for i,j in edges}
        app=lambda X,Y:(left(X-{(0,0)})|right(Y-{(0,0)})|seam)
        H=left(B)|right(B)|seam
        deg=[0]*(2*n)
        for i,j in H:
            deg[i]+=1;deg[n+j]+=1
        assert set(deg)=={4}
        C=app(P,P);A=app(E,P);F=left(P)|right(P)
        assert C<=H and A<=H and F<=H
        assert is_cycle(n,C) and is_cycle(n,A) and not is_cycle(n,F)
        assert len(F-C)==2 and len(A-C)==(m-1)//2
        if m<=42:
            swaps=0
            unseen=H-C
            for (a,b),(c,d) in combinations(C,2):
                if a==c or b==d:continue
                if (a,d) in unseen and (c,b) in unseen:swaps+=1
            assert swaps>=1 and (m<8 or swaps==1)
    for m in range(6,int(argv[1])+1 if len(argv)>1 else 13):
        print(*brute(m),flush=True)
