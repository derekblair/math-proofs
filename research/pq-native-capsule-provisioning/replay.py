#!/usr/bin/env python3
"""Exact ideal provisioning controls; no KEM implementation or external effects."""
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement
from math import ceil
from random import Random

def clip(c,r,x):return sum(min(v,x)for v in sorted(c)[:r])
def dep(c,r,l):
    c=sorted(c);assert 0<l<=sum(c[:r])
    return max(F(l-sum(c[:j]),r-j)for j in range(r))
def combdepth(c,r,l):
    d=0;x=F(0)
    while d<l:
        m=sum(v>x for v in c)
        rate=m-(len(c)-r)
        assert rate>0
        if d+rate>=l:return x+F(l-d,rate)
        d+=rate;x+=1
    return x

def arithmetic():
    profiles=shapes=records=0
    for n in range(2,9):
        layout=list(combinations_with_replacement(range(5),n))
        opt={}
        for C in layout:
            for r in range(1,n+1):
                q0=sum(C[:r])
                for l in range(1,q0+1):
                    D=dep(C,r,l)
                    assert D==combdepth(C,r,l)
                    assert clip(C,r,D)==l
                    M=sum(C);mino=l+(n-r)*ceil(F(l,r))
                    assert M>=mino
                    key=(r,l,M)
                    opt[key]=min(opt.get(key,D),D)
                    records+=1
                profiles+=1
        for (r,l,M),x in opt.items():
            q,s=divmod(M,n)
            bal=(q,)*(n-s)+(q+1,)*s
            assert sum(bal[:r])>=l and dep(bal,r,l)==x
            shapes+=1
        for r in range(1,n+1):
            for d in range(1,4*r+1):
                M=d+(n-r)*ceil(F(d,r))
                assert min(sum(C)for C in layout if sum(C[:r])>=d)==M
    print(profiles,'bounded capacity profiles;',records,'depth instances;',
          shapes,'exact fixed-count optimal balance checks',flush=True)

Q=7
def vec0(N):return [0]*N
def add(A,B,k=1):return [(x+k*y)%Q for x,y in zip(A,B)]
def rank(rows):
    B={}
    for R in rows:
        v=list(R)
        for i in range(len(v)):
            x=v[i]
            if not x:continue
            if i in B:v=add(v,B[i],-x)
            else:
                M=pow(x,-1,Q);B[i]=[(a*M)%Q for a in v];break
    return len(B)
def interp(A,B):
    A=[list(R)for R in A];B=[list(R)for R in B];n=len(A)
    for i in range(n):
        j=next(j for j in range(i,n)if A[j][i])
        A[i],A[j]=A[j],A[i];B[i],B[j]=B[j],B[i]
        z=pow(A[i][i],-1,Q)
        A[i]=[v*z%Q for v in A[i]];B[i]=[v*z%Q for v in B[i]]
        for j in range(n):
            if j==i or not A[j][i]:continue
            z=A[j][i];A[j]=add(A[j],A[i],-z);B[j]=add(B[j],B[i],-z)
    return B

def build(c,h,t,l,pr):
    n=len(c);r=t-h;d0=n-t
    taken=ceil(dep(c,r,l));slots=sum(c)+pr
    unit=lambda j:[int(i==j)for i in range(slots)]
    pads=[];off=0
    for v in c:pads.append([unit(j)for j in range(off,off+v)]);off+=v
    assert off+pr==slots
    S=[];W=[];lay=[]
    for j in range(taken):
        V=[i for i in range(n)if c[i]>j]
        m=len(V);tau=m-d0
        s=min(l,tau-h);p=min(s,pr)
        assert s>0 and tau>h
        l-=s;pr-=p
        # p top coefficients independently prescribed; the other
        # coefficients fit each of the fixed low-degree anchor pads.
        z=tau-p;H=[unit(off+i)for i in range(p)];off+=p
        evil=[list(pads[i][j])for i in V[:z]]
        for a,site in enumerate(V[:z]):
            for k,P in enumerate(H,start=z):evil[a]=add(evil[a],P,-pow(site,k,Q))
        L=interp([[pow(site,k,Q)for k in range(z)]for site in V[:z]],evil)
        P=L+H
        assert h+s-p<=z
        S.extend(L[h:h+s-p]+H)
        for site in V[z:]:
            R=vec0(slots)
            for k,term in enumerate(P):R=add(R,term,pow(site,k,Q))
            W.append(add(R,pads[site][j],-1))
        lay.append(V)
    assert not l and not pr and off==slots
    return W,S,pads,lay

def linear_replay():
    rng=Random(416)
    cases={(5,1,4,(0,1,2,2,2),3,2),(6,2,4,(1,1,2,2,3,3),2,1),
           (6,1,3,(0,1,1,2,2,2),1,1)}
    for _ in range(170):
        n=rng.randint(2,6);t=rng.randint(1,n);h=rng.randrange(t)
        C=tuple(rng.randint(0,4)for j in range(n));r=t-h
        if not sum(sorted(C)[:r]):continue
        l=rng.randint(1,sum(sorted(C)[:r]));p=rng.randint(0,l)
        cases.add((n,h,t,C,l,p))
    priv=rec=act=partial=0
    for n,h,t,C,l,p in sorted(cases):
        W,S,X,lay=build(C,h,t,l,p)
        r=t-h;d0=n-t
        assert rank(W)==len(W)==d0*ceil(dep(C,r,l))+p
        assert len(S)==l
        partial+=dep(C,r,l).denominator>1
        for F0 in combinations(range(n),h):
            O=[a for i in F0 for a in X[i]]
            assert rank(W+O)==len(W)+len(O)
            assert rank(W+O+S)==rank(W+O)+l,(n,h,t,C,l,p,F0)
            priv+=1
        for A in combinations(range(n),t):
            U=W+[x for i in A for x in X[i]]
            assert rank(U+S)==rank(U);rec+=1
        for b in range(d0//2+1):
            a=d0-2*b
            for E in combinations(range(n),a):
              for B in combinations([i for i in range(n)if i not in E],b):
                for V in lay:
                    try1=len(set(V)&set(E));try2=len(set(V)&set(B))
                    assert try1+2*try2 < d0+1
                    act+=1
    assert partial
    print(len(cases),'exact encoded layouts;',partial,'nonintegral-depth layouts;',
          priv,'privacy sets;',rec,'recovery sets;',act,'physical active layer supports',flush=True)


def literal_replay():
    from collections import defaultdict,Counter
    from itertools import product
    states=privacy=functions=0
    for C,h,t,l,p in [((1,2,2),0,2,3,1),((0,1,1,1),1,3,1,1)]:
        W,S,X,_=build(C,h,t,l,p)
        n=len(C)
        recover={A:{}for A in combinations(range(n),t)}
        hist={F:defaultdict(Counter)for F in combinations(range(n),h)}
        def evals(R,Z):return tuple(sum(a*b for a,b in zip(x,Z))%Q for x in R)
        for Z in product(range(Q),repeat=sum(C)+p):
            wh,secret=evals(W,Z),evals(S,Z)
            Xv=[evals(a,Z)for a in X]
            for F,T in hist.items():
                T[(wh,tuple(Xv[i]for i in F))][secret]+=1
            for A,T in recover.items():
                K=(wh,tuple(Xv[i]for i in A))
                assert K not in T or T[K]==secret
                T[K]=secret
            states+=1
        for T in hist.values():
            for counter in T.values():
                assert len(counter)==Q**l and len(set(counter.values()))==1
                privacy+=1
        functions+=sum(len(T)for T in recover.values())
    n,d0,h=24,11,3;r=n-d0-h
    assert 1+(n-r)==15
    assert 15*1088+d0*32==16672
    assert 15*1088+(d0+1)*32==16704
    assert 16*1088>16704
    print(states,'complete literal input worlds;',privacy,'literal privacy branches;',
          functions,'literal reconstruction fibres; exact packet arithmetic',flush=True)

if __name__=='__main__':arithmetic();linear_replay();literal_replay()
