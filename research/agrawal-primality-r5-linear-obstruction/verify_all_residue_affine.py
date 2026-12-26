#!/usr/bin/env python3
from math import gcd,isqrt,prod
from random import Random

def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))

def det(A):
    # Fraction-free Bareiss elimination.
    A=[a[:] for a in A];N=len(A);prev=sign=1
    for k in range(N-1):
        if not A[k][k]:
            p=next((i for i in range(k+1,N) if A[i][k]),None)
            if p is None:return 0
            A[k],A[p]=A[p],A[k];sign=-sign
        x=A[k][k]
        for i in range(k+1,N):
            for j in range(k+1,N):
                num=A[i][j]*x-A[i][k]*A[k][j]
                assert num%prev==0
                A[i][j]=num//prev
        for i in range(k+1,N):A[i][k]=0
        prev=x
    return sign*A[-1][-1]

def row_poly(a,others,e):
    v=[1]
    for b in others:
        p=[0]*(len(v)+1)
        for i,x in enumerate(v):p[i]+=(a-b)*x;p[i+1]+=b*x
        v=p
    while len(v)<=e:v.append(0)
    v[e]-=a**len(others)
    return v

def resultant(d,F):
    # Matrix of multiplication by F modulo 1+z+...+z^(d-1).
    C=[]
    for i in range(d-1):
        row=[0]*d
        for j,v in enumerate(F):row[(i+j)%d]+=v
        C.append([v-row[-1] for v in row[:-1]])
    return det(C)

def value(F,q):
    x=0
    for v in reversed(F):x=x*q+v
    return x

def ring_pp(r,l,p=None):
    j=r//l;d=r-j
    one=(1,)+(0,)*(d-1)
    def reduce(c):
        for k in range(r-1,d-1,-1):
            v=c[k]
            if v:
                for s in range(l):c[k-d+s*j]-=v
        return tuple(v if p is None else v%p for v in c[:d])
    def root(a):
        c=[0]*r;c[a%r]=1
        return reduce(c)
    def mul(a,b):
        c=[0]*r
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:c[(i+j)%r]+=x*y
        return reduce(c)
    def sub(a,b):return tuple(x-y if p is None else (x-y)%p for x,y in zip(a,b))
    def power(a,n):
        z=one
        while n:
            if n&1:z=mul(z,a)
            n//=2
            if n:a=mul(a,a)
        return z
    def scalar(a):return (a if p is None else a%p,)+one[1:]
    return one,root,mul,sub,power,scalar

def cl(a,r):
    z=a%r
    return min(z,r-z)

norms=determinants=local=outside=0
for r,l in ((5,5),(7,7),(8,2),(9,3),(11,11),(13,13),(16,2),(25,5),(27,3)):
    C={cl(a,r) for a in range(1,r) if gcd(a,r)==1}
    one,root,mul,sub,power,scalar=ring_pp(r,l)
    def w(a,root=root,mul=mul,sub=sub,one=one):
        return mul(sub(root(a),one),sub(root(-a),one))
    if len(C)==1:continue
    for q in (2,3,5,7,11,13,17):
        if gcd(q,r)!=1:continue
        h=next(k for k in range(1,len(C)+1) if cl(pow(q,k,r),r)==1)
        subH={cl(pow(q,k,r),r) for k in range(h)}
        assert len(subH)==h
        cosets={tuple(sorted({cl(a*b,r) for b in subH})) for a in C}
        gs=[]
        for U in cosets:
            g=one
            for a in U:g=mul(g,w(a))
            gs.append(g)
        z=one
        for g in gs:z=mul(z,g)
        assert z==scalar(l) and len(set(gs))==len(gs)
        norms+=2

        oneq,rootq,mulq,subq,powq,scq=ring_pp(r,l,q)
        def wq(a):return mulq(subq(rootq(a),oneq),subq(rootq(-a),oneq))
        u=subq(rootq(1),oneq)
        period_exp=next(k for k in range(1,2*len(C)+1) if pow(q,k,r)==1)
        group_exp=q**period_exp-1
        # Guaranteed, nonvacuous congruences at a single factor q,
        # with arbitrary synthetic (not necessarily prime) cofactors.
        for e in range(h):
            m=q**e+2*group_exp
            assert gcd(m,r)==1 and powq(u,m)==subq(rootq(m),oneq)
            assert pow(l,m-1,q)==1
            g=wq(1);beta=powq(g,q-1)
            assert powq(g,m)==wq(m)
            assert powq(g,q**h)==g
            if h>=2:
                S=(q**h-1)//(q-1)
                assert powq(beta,S)==oneq
                a=q-1
                F=row_poly(a,[m-1],e)
                # Avoid the deliberately proportional m=q case, which
                # never occurs here since m>q under the selected control.
                assert value(F,q)==a*(m-q**e)
                D=resultant(h,F);assert D and D%gcd(S,value(F,q))==0
                assert powq(beta,abs(D)%S)==oneq
                determinants+=1
            local+=1
        # In the incompatible branch, verify the exact norm relation
        # holds whenever the antecedent happens in this bounded scan.
        z=oneq
        for m in range(1,301):
            z=mulq(z,u)
            if gcd(m,r)!=1 or cl(m,r) in subH:continue
            assert tuple(sorted({cl(m*a,r) for a in subH})) not in (tuple(sorted(subH)),)
            if z!=subq(rootq(m),oneq):continue
            G=Gm=oneq
            for a in subH:G=mulq(G,wq(a));Gm=mulq(Gm,wq(m*a))
            assert powq(G,q)==G and powq(G,m)==Gm
            assert powq(Gm,q-1)==powq(G,q-1)
            outside+=1
print(f'{norms} subgroup-norm controls; {determinants} resultants; {local} nonvacuous local tests; {outside} incompatible passing examples')

def cyclic_remainder(r,N):
    def mul(a,b):
        c=[0]*r
        for i,u in enumerate(a):
            if u:
                for j,v in enumerate(b):
                    if v:c[(i+j)%r]=(c[(i+j)%r]+u*v)%N
        return c
    one=[1]+[0]*(r-1);g=[N-1,1]+[0]*(r-2);n=N
    while n:
        if n&1:one=mul(one,g)
        n//=2
        if n:g=mul(g,g)
    one[N%r]=(one[N%r]-1)%N;one[0]=(one[0]+1)%N
    return one

crt=folds=0
for r,ds in ((12,(4,3)),(15,(3,5)),(18,(2,9)),(20,(4,5)),(24,(8,3)),
             (45,(9,5)),(63,(9,7)),(80,(16,5)),(112,(16,7)),(378,(2,27,7))):
    for N in range(3,42):
        if gcd(r,N)!=1:continue
        assert ((N*N-1)%r==0)==all((N*N-1)%s==0 for s in ds)
        crt+=1
        f=cyclic_remainder(r,N)
        for s in ds:
            projected=[sum(f[j] for j in range(k,r,s))%N for k in range(s)]
            assert projected==cyclic_remainder(s,N)
            folds+=1
print(f'{crt} CRT exception controls and {folds} exact cyclic-quotient projection controls')
