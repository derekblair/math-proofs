from collections import Counter
from itertools import combinations

def W(a):
    A=list(a);s=1
    while s<len(A):
        for b in range(0,len(A),2*s):
            for j in range(s):
                x,y=A[b+j],A[b+j+s]
                A[b+j],A[b+j+s]=x+y,x-y
        s*=2
    return A
def conv(a,b):
    q=W([x*y for x,y in zip(W(a),W(b))]);n=len(a)
    assert all(x%n==0 for x in q)
    return [x//n for x in q]
def dot(a,b):return (a&b).bit_count()&1
def parity_sums(a):
    z=sum(a)
    return [(z-v)//2 for v in W(a)]
def grow(L,M,r,stats):
    # No hidden basis, noise support, or intended rank passed in.
    V=[0]*M;basis=[];U=[0]*len(L);b=[M]
    for i in sorted(range(len(L)),key=lambda i:(r[i],i)):
        z=b[:]
        for j in L[i]:z[V[j]]-=2
        t=len(basis);H=W(z)
        u=max(range(len(H)),key=H.__getitem__)
        assert not ((M-H[u])%2)
        distance=(M-H[u])//2
        if distance>(t+1)*r[i]:
            U[i]=1<<t;basis.append(i);b=[0]*(2<<t)
            for j in L[i]:V[j]|=U[i]
            for a in V:b[a]+=1
            stats['basis additions']+=1
        else:U[i]=u
    T=len(b)
    groups=[[] for _ in b]
    for j,a in enumerate(V):groups[a].append(j)
    E=[]
    for i,u in enumerate(U):
        B={j for v,A in enumerate(groups) if dot(u,v) for j in A}
        q={j:1 for j in L[i]-B}|{j:-1 for j in B-L[i]}
        assert len(q)<=(len(basis)+1)*r[i]
        E.append(q)
    return U,V,E,T

def count(L,R,r,stats,debug=False):
    U,V,E,T=grow(L,R,r,stats);N=len(U)
    a=[0]*T;b=[0]*T
    for u in U:a[u]+=1
    for v in V:b[v]+=1
    ss=[R-z for z in W(b)]
    c=lambda u,x:(ss[u]+ss[x]-ss[u^x])//4
    ac=conv(a,a);asc=conv(a,ss)
    num=2*N*sum(f*s*s for f,s in zip(a,ss))+2*sum(f*s for f,s in zip(a,ss))**2
    num+=sum(f*s*s for f,s in zip(ac,ss))-4*sum(f*s*z for f,s,z in zip(a,ss,asc))
    assert not num%16
    base=num//16
    F=[0]*(T*T);Z=[Counter() for _ in V];G=Counter();xn=0
    for u,h in zip(U,E):
        v=[0]*T
        for j,k in h.items():
            v[V[j]]+=k
            Z[j][u]+=k
            F[u*T+V[j]]+=k
            for x,w in h.items():G[j,x]+=k*w
        X=parity_sums(v)
        xn+=sum(f*x*x for f,x in zip(a,X))
    Fr=[sum(F[u*T:(u+1)*T]) for u in range(T)]
    Fc=[sum(F[v::T]) for v in range(T)]
    H=W(F);sym=sum(F[u*T+v]*H[v*T+u] for u in range(T) for v in range(T))
    q=sum(F)**2-2*sum(x*y for x,y in zip(Fr,W(Fc)))+sym
    assert not q%4
    xt=q//4
    F3={u:parity_sums([a[x]*c(u,x) for x in range(T)]) for u in set(U)}
    mx=sum(w*F3[u][V[j]] for u,h in zip(U,E) for j,w in h.items())
    K=[parity_sums([Z[j][u] for u in range(T)]) for j in range(R)]
    mn=sum(f*x*x for Q in K for f,x in zip(b,Q))
    xz=sum(w*K[j][V[i]] for (i,j),w in G.items())
    gn=sum(z*z for z in G.values())
    Frob=base+2*xn+2*xt+4*mx+2*mn+4*xz+gn
    deg=Counter(j for A in L for j in A)
    stripped=Frob-sum(len(A)**2 for A in L)-sum(x*(x-1) for x in deg.values())
    assert stripped>=0 and not stripped%4
    if debug:
        B=[[dot(u,v) for v in V] for u in U]
        m=lambda A,C:[[sum(x*y for x,y in zip(ar,cr)) for cr in C] for ar in A]
        D=[[h.get(j,0) for j in range(R)] for h in E]
        M,X,F=m(B,B),m(B,D),m(D,D)
        ip=lambda A,C:sum(x*y for b,e in zip(A,C) for x,y in zip(b,e))
        assert (base,xn,xt,mx,mn,xz,gn)==(ip(M,M),ip(X,X),ip(X,list(zip(*X))),ip(M,X),ip(M,F),ip(X,F),ip(F,F))
        stats['seven independent Gram terms']+=1
    return stripped//4,T,E
