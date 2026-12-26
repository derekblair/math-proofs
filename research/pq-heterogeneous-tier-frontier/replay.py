#!/usr/bin/env python3
"""Exact-certified synthetic LP frontier/field-layout controls; no native crypto."""
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement
from math import lcm
from random import Random
from scipy.optimize import linprog

def optimize(A,B,C):
    ans=linprog(C,A_ub=A,b_ub=B,bounds=(0,None),method='highs')
    def rat(v):return F(float(v)).limit_denominator(1000000)
    def dot(x,y):return sum(a*b for a,b in zip(x,y))
    if not ans.success:
        assert ans.status==2
        bad=linprog([0]*len(B),A_ub=[[-a[i]for a in A]for i in range(len(C))]+[B],
                    b_ub=[0]*len(C)+[-1],bounds=(0,None),method='highs')
        assert bad.success
        y=list(map(rat,bad.x))
        assert min(y)>=0 and dot(y,B)<0
        assert all(sum(y[j]*A[j][i]for j in range(len(B)))>=0 for i in range(len(C)))
        return None,None
    x=list(map(rat,ans.x))
    y=[-rat(v)for v in ans.ineqlin.marginals]
    assert min(x)>=0 and min(y)>=0
    assert all(dot(a,x)<=b for a,b in zip(A,B))
    assert all(C[i]+sum(y[j]*A[j][i]for j in range(len(B)))>=0 for i in range(len(C)))
    assert dot(C,x)==-dot(B,y)
    return dot(C,x),x

def model(C,T,E,h,style):
    n=len(C);m=len(T);R=[t-h for t in T];D=[n-t for t in T]
    C=sorted(C)
    if style=='ordered-reduced':C=C[:n-h]
    N=len(C);V=N*m+m
    A=[];B=[]
    i=lambda k,j:k*m+j
    L=lambda j:N*m+j
    def put(items,c):
        a=[0]*V
        for k,v in items:a[k]+=v
        A.append(a);B.append(c)
    for k,c in enumerate(C):
        put([(i(k,j),1)for j in range(m)],c)
    for j,r in enumerate(R):
        for k in range(N):
            put([(i(k,j),1),(L(j),-1)],0)
            if style=='ordered-reduced' and k:
                put([(i(k-1,j),1),(i(k,j),-1)],0)
        if style=='ordered-reduced':
            put([(i(k,j),-1)for k in range(r)],-E[j])
        else:
            for S in combinations(range(N),r):
                put([(i(k,j),-1)for k in S],-E[j])
    g,x=optimize(A,B,[0]*(N*m)+D)
    return g,(None if x is None else [x[j:N*m:m]for j in range(m)])

def classes(n,M,T,E,h,beta=1):
    m=len(T);q,s=divmod(M,n);A=[];B=[];R=[t-h for t in T]
    def put(items,c):
        a=[0]*(2*m)
        for k,v in items:a[k]=v
        A.append(a);B.append(c)
    put([(j,1)for j in range(m)],q*beta)
    put([(m+j,1)for j in range(m)],(q+bool(s))*beta)
    for j,r in enumerate(R):
        put([(j,1),(m+j,-1)],0)
        if not s:put([(j,-1),(m+j,1)],0)
        u=min(r,n-s);v=r-u
        put([(j,-u),(m+j,-v)],-E[j])
    return optimize(A,B,[0]*m+[n-t for t in T])[0]

Q=7
def add(A,B,k=1):return [(x+k*y)%Q for x,y in zip(A,B)]
def rank(rows,width):
    V={}
    for a in rows:
        a=list(a)
        for i in range(width):
            x=a[i]
            if not x:continue
            if i in V:a=add(a,V[i],-x)
            else:
                V[i]=[(v*pow(x,-1,Q))%Q for v in a];break
    return len(V)
def interp(A,B):
    A=list(map(list,A));B=list(map(list,B));n=len(A)
    for i in range(n):
        j=next(j for j in range(i,n)if A[j][i])
        A[i],A[j]=A[j],A[i];B[i],B[j]=B[j],B[i]
        z=pow(A[i][i],-1,Q)
        A[i]=[v*z%Q for v in A[i]];B[i]=[v*z%Q for v in B[i]]
        for j in range(n):
            if j==i or not A[j][i]:continue
            z=A[j][i];A[j]=add(A[j],A[i],-z);B[j]=add(B[j],B[i],-z)
    return B

def stripe(c,h,t,l,p):
    n=len(c);d=n-t
    dim=sum(c)+p
    unit=lambda j:[int(i==j)for i in range(dim)]
    X=[];off=0
    for v in c:X.append([unit(j)for j in range(off,off+v)]);off+=v
    W=[];S=[]
    for level in range(max(c)):
        if not l:break
        D=[i for i in range(n)if c[i]>level]
        tau=len(D)-d;s=min(l,tau-h)
        assert s>0
        k=min(p,s);l-=s;p-=k
        z=tau-k;P=[unit(j)for j in range(off,off+k)];off+=k
        rhs=[list(X[i][level])for i in D[:z]]
        for j,site in enumerate(D[:z]):
            for i,V in enumerate(P,start=z):rhs[j]=add(rhs[j],V,-pow(site,i,Q))
        U=interp([[pow(i,j,Q)for j in range(z)]for i in D[:z]],rhs)
        S+=U[h:h+s-k]+P
        for site in D[z:]:
            V=[0]*dim
            for j,R in enumerate(U+P):V=add(V,R,pow(site,j,Q))
            W.append(add(V,X[site][level],-1))
    assert l==p==0 and off==dim
    return dim,W,S,X

def layers(C,T,E,h,g,a):
    n=len(C);scale=lcm(*(z.denominator for V in a for z in V))
    if scale>8 or n>Q:return None
    pieces=[]
    for j,V in enumerate(a):
        full=V+[V[-1]]*h
        x=[int(scale*t)for t in full]
        pieces.append(stripe(x,h,T[j],E[j]*scale,j%2))
    d=sum(L for L,_,_,_ in pieces)
    off=0;WW=[];SS=[];XX=[[]for _ in C]
    for L,W,S,X in pieces:
        def embed(rows):return [[0]*off+list(r)+[0]*(d-off-L)for r in rows]
        WW+=embed(W);SS.append(embed(S))
        for i in range(n):XX[i]+=embed(X[i])
        off+=L
    assert all(len(v)<=Ci*scale for v,Ci in zip(XX,sorted(C)))
    expected=g*scale+sum(j%2 for j in range(len(T)))
    assert len(WW)==expected and rank(WW,d)==expected
    bits=[0,0]
    for F0 in combinations(range(n),h):
        O=[z for i in F0 for z in XX[i]]
        assert rank(WW+O,d)==len(WW)+len(O)
        assert rank(WW+O+sum(SS,[]),d)==len(WW)+len(O)+sum(map(len,SS))
        bits[0]+=1
    for j,t in enumerate(T):
        for A in combinations(range(n),t):
            O=WW+[z for i in A for z in XX[i]]
            assert rank(O+SS[j],d)==rank(O,d)
            bits[1]+=1
    # Add spare private noise and exercise the exact terminal residual
    # allocation on this synthetic posterior. This does not improve storage.
    Z=d+n
    emb=lambda rows:[list(v)+[0]*n for v in rows]
    WP=emb(WW);SP=emb(sum(SS,[]));XP=[emb(row)for row in XX]
    for k in range(n):
        u=[0]*Z;u[d+k]=1;XP[k].append(u)
    I=range(n-h);F0=range(n-h,n)
    B=WP+[v for k in F0 for v in XP[k]]
    A=[v for k in I for v in XP[k]]
    H0=rank(B,Z)
    H=[rank(B+XP[k],Z)-H0 for k in I]
    nu=rank(B+SP+A,Z)-rank(B+SP,Z)
    assert nu>=n-h>0
    R=[t-h for t in T]+[n-h]
    targets=[e*scale for e in E]+[nu]
    assert model(H,R,targets,0,'unordered-full')[0] is not None
    assert sum(H)-(rank(B+A,Z)-H0)>=g*scale
    return scale,bits

def run():
    # Two tiers whose separately optimized depths are not jointly attainable.
    c=(1,2,2,2,2);t=(2,4);ell=(1,2);h=1
    H,_=model(c,t,ell,h,'ordered-reduced')
    assert H==4
    assert sum(model(c,(q,),(r,),h,'ordered-reduced')[0]for q,r in zip(t,ell))==F(11,3)
    assert model(c,t,(1,3),h,'ordered-reduced')[0] is None
    # An optimum of 2.5 field words is a two-copy aligned construction,
    # not an asserted one-shot code over whole finite-field words.
    unitcap=(2,2,2,2); twoT=(2,3); twoE=(1,1)
    g,A=model(unitcap,twoT,twoE,1,'ordered-reduced')
    assert g==F(5,2)
    assert layers(unitcap,twoT,twoE,1,g,A)[0]==2
    # Check matched examples in opaque native words/bits.
    assert classes(24,15,(13,16),(128,128),3,256)==1664
    assert classes(24,14,(13,16),(128,128),3,256) is None
    assert classes(24,12,(16,),(128,),3,256)==1024
    assert 15*1088+208==16528 and 15*1088+240==16560 and 16*1088>16560
    assert 27*1088+176+128==29680
    rng=Random(582)
    feas=imposs=enc=fractional=privacy=recovery=0
    for z in range(200):
        n=rng.randrange(2,8);h=rng.randrange(n)
        m=rng.randrange(2,4)
        T=[rng.randint(h+1,n)for _ in range(m)]
        E=[rng.randrange(1,5)for _ in range(m)]
        C=[rng.randrange(5)for _ in range(n)]
        g,a=model(C,T,E,h,'ordered-reduced')
        q,_=model(C,T,E,h,'unordered-full')
        assert g==q,(n,h,T,E,C,g,q)
        if g is None:imposs+=1;continue
        feas+=1
        if z%2==0:
            out=layers(C,T,E,h,g,a)
            if out:
                enc+=1;fractional+=out[0]>1;privacy+=out[1][0];recovery+=out[1][1]
    for z in range(72):
        n=rng.randrange(3,7);h=rng.randrange(0,n-1);m=rng.randrange(2,4)
        T=[rng.randint(h+1,n)for _ in range(m)]
        R=[x-h for x in T]
        cols=[sorted(rng.randrange(1,4)for _ in range(n))for _ in range(m)]
        E=[rng.randint(1,sum(v[:r]))for v,r in zip(cols,R)]
        C=[sum(v[i]for v in cols)for i in range(n)]
        g,a=model(C,T,E,h,'ordered-reduced')
        q,_=model(C,T,E,h,'unordered-full')
        assert g is not None and g==q
        feas+=1
        out=layers(C,T,E,h,g,a)
        if out:
            enc+=1;fractional+=out[0]>1;privacy+=out[1][0];recovery+=out[1][1]
    print(feas,'feasible and',imposs,'infeasible exact rational LP pairs;',
          enc,'field-layer plus terminal residual encodings;',fractional,'scaled alignments;',
          privacy,'privacy and',recovery,'recovery checks',flush=True)
    equal=bal=0
    for n in range(2,6):
      for z in range(8):
        h=rng.randrange(n)
        T=[rng.randint(h+1,n)for _ in range(2)]
        E=[rng.randrange(1,5)for _ in range(2)]
        cache={}
        for C in combinations_with_replacement(range(4),n):
            M=sum(C)
            if M not in cache:
                a,b=divmod(M,n)
                cap=[a]*(n-b)+[a+1]*b
                exact=model(cap,T,E,h,'ordered-reduced')[0]
                assert exact==classes(n,M,T,E,h)
                cache[M]=exact;equal+=1
            F0=cache[M]
            v=model(C,T,E,h,'ordered-reduced')[0]
            if v is not None:assert F0 is not None and F0<=v
            bal+=1
    print(equal,'two-class equivalences;',bal,'balanced-capsule dominance checks',flush=True)

if __name__=='__main__':run()
