from itertools import combinations
from time import monotonic
from collections import defaultdict
import sys

def roster(n,w):
    U=(1<<n)-1
    A=[((1<<w)-1)<<i for i in range(n-w+1)]
    S={0,*A,*(x|y for x,y in combinations(A,2))}
    by=defaultdict(set)
    for a in S:
        L=U^a;i=0
        while i<n:
            if not (L>>i)&1:i+=1;continue
            j=i
            while j<n and (L>>j)&1:j+=1
            C=((1<<j)-1)^((1<<i)-1)
            by[C].add(L);i=j
    return sorted((L,C) for C,R in by.items() for L in R if not any(M!=L and M&L==M for M in R))

def solve(n,w,timelimit=3):
    D=roster(n,w); k=len(D)
    N=[0]*k
    for i,(L,C) in enumerate(D):
        for j,(M,F) in enumerate(D[:i]):
            if (C&~M)|(F&~L):N[i]|=1<<j;N[j]|=1<<i
    clique=[]
    # Guaranteed clique via intervals sharing one central slot, plus greedy trials.
    for bit in range(n):
        q={C:i for i,(L,C) in enumerate(D) if (C>>bit)&1}
        V=list(q.values())
        assert all((N[i]>>j)&1 for i,j in combinations(V,2))
        if len(V)>len(clique):clique=V
    for seed in sorted(range(k),key=lambda i:N[i].bit_count(),reverse=True):
        chosen=[seed];q=N[seed]
        while q:
            j=max((i for i in range(k) if (q>>i)&1),key=lambda i:(N[i]&q).bit_count())
            chosen.append(j);q&=N[j]
        if len(chosen)>len(clique):clique=chosen
    def greedy():
        q=(1<<k)-1;labels=[-1]*k;adj=[0]*k; m=0
        while q:
            i=max((i for i in range(k) if (q>>i)&1),key=lambda i:(adj[i].bit_count(),(N[i]&q).bit_count()))
            b=(~adj[i])&-(~adj[i]);labels[i]=b.bit_length()-1;m=max(m,b.bit_length());q^=1<<i
            h=N[i]&q
            while h:
                a=h&-h;h^=a;adj[a.bit_length()-1]|=b
        return m,labels
    upper,L=greedy();lb=len(clique)
    if lb==upper:return k,lb,upper,L,clique
    start=monotonic()
    colors=[1<<v for v in clique]
    labels=[-1]*k
    for e,v in enumerate(clique):labels[v]=e
    free=((1<<k)-1) ^ sum(colors)
    def search(q,goal):
        if monotonic()-start>timelimit:raise TimeoutError
        if not q:return True
        best=(-1,-1)
        i=-1;ban=0
        for r in range(k):
            if not (q>>r)&1:continue
            c=sum(1<<j for j,m in enumerate(colors) if m&N[r])
            s=(c.bit_count(),(N[r]&q).bit_count())
            if s>best:i=r;best=s;ban=c
        bit=1<<i
        for j,z in enumerate(colors):
            if (ban>>j)&1:continue
            colors[j]|=bit;labels[i]=j
            if search(q^bit,goal):return True
            colors[j]=z
        if len(colors)<goal:
            labels[i]=len(colors);colors.append(bit)
            if search(q^bit,goal):return True
            colors.pop()
        labels[i]=-1
        return False
    for goal in range(upper-1,lb-1,-1):
        try:
            if not search(free,goal):return k,goal+1,upper,L,clique
        except TimeoutError:return k,lb,upper,L,clique
        upper=goal;L=labels.copy()
        colors[:]=[1<<v for v in clique]
    return k,lb,upper,L,clique
if __name__=='__main__':
    import json
    out=[]
    for n in range(3,9):
        for w in range(1,n):
            rows=roster(n,w)
            _,lo,hi,color,clique=solve(n,w,2)
            assert lo==hi,(n,w,lo,hi)
            H=[0]*hi
            for (_,C),c in zip(rows,color):H[c]|=C
            out.append({'n':n,'w':w,'supports':H,'clique':[rows[i] for i in clique]})
    print(json.dumps(out,sort_keys=True,separators=(',',':')))
