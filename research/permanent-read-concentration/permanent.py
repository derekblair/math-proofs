"""Exact deterministic polynomial-space permanent by read-k signed shifts."""
from itertools import product
from math import prod

def croot(n,k):
    a,z=0,max(1,n)
    while z-a>1:
        m=(a+z)//2
        if m**k<n:a=m
        else:z=m
    return z

def signs(k):
    for x in product((-1,1),repeat=k):yield x,prod(x)

def tails(n,Q):
    out=[[1]*(n+1)]
    for j in range(n):
        T=out[-1]
        out.append([(Q-1)*T[k]+(T[k-1] if k else 0) for k in range(n+1)])
    return out

def split(A,b):
    n=len(A)
    assert all(len(r)==n and all(v in (0,1) for v in r) for r in A)
    return [[j-b for j in range(b,n) if r[j]] for r in A],[[j for j in range(b) if r[j]] for r in A]

def constants(H,x):return [sum(x[j] for j in r) for r in H]

def choose(H,b,M):
    n=len(H);Q=2*M+1;T=tails(n,Q);slide=[Q**j for j in range(n+1)]
    def num(s,k,r):
        return 0 if k<0 else T[s][min(s,k)]*slide[r-s]
    cur=initial=sum(num(sum(abs(c)<=M for c in constants(H,x)),b,n)
                    for x,_ in signs(n-b))
    v=[];trace=[]
    for i in range(n):
        sc0=0;delta=[0]*Q
        for x,_ in signs(n-b):
            C=constants(H,x);k=b-sum(a==c for a,c in zip(v,C))
            if k<0:continue
            r=n-i-1;s=sum(abs(c)<=M for c in C[i+1:])
            base=num(s,k,r);sc0+=base
            if abs(C[i])<=M:delta[C[i]+M]+=num(s,k-1,r)-base
        sc=[sc0+d for d in delta]
        assert min(sc)>=0 and sum(sc)==cur
        j=min(range(Q),key=lambda x:sc[x]);cur=sc[j];v.append(j-M)
        trace.append((cur,slide[n-i-1]))
    return v,cur,(initial,slide[n]),trace

def low(C,L,b):
    total=0
    for X,w in signs(b):
        P=[1]+[0]*b
        for j,E in enumerate(L):
            z=sum(X[i] for i in E)
            for k in range(b,-1,-1):
                P[k]=P[k]*C[j]+(P[k-1]*z if k else 0)
        total+=P[b]*w
    return total

def low_dp(C,L,b):
    T={0:1}
    for j,E in enumerate(L):
        D={}
        for S,v in T.items():
            D[S]=D.get(S,0)+v*C[j]
            for x in E:
                if not S>>x&1:
                    K=S|1<<x;D[K]=D.get(K,0)+v
        T=D
    return T.get((1<<b)-1,0)

def count(A,b=None,M=None,shift=None,audit=False):
    n=len(A)
    d=max(map(sum,A),default=0)
    D=max((sum(A[i][j] for i in range(n)) for j in range(n)),default=0)
    if M is None:M=8*max(croot(d,2),croot(d*D,3))
    if b is None:b=n//(100*max(M,1))
    assert 0<=b<=n and M>=0
    H,L=split(A,b)
    if shift is None:shift,goal,initial,trace=choose(H,b,M)
    else:goal=None;initial=None;trace=None
    assert len(shift)==n and all(abs(s)<=M for s in shift)
    out=live=0
    for x,w in signs(n-b):
        C=[x-y for x,y in zip(constants(H,x),shift)]
        if C.count(0)>b:
            if audit:assert low_dp(C,L,b)==0
            continue
        live+=1;s=low(C,L,b)
        if audit:assert s==2**b*low_dp(C,L,b)
        out+=w*s
    if goal is not None:assert live==goal
    k,r=divmod(out,2**n)
    assert r==0 and k>=0
    return k,(live,tuple(shift),initial,trace)
