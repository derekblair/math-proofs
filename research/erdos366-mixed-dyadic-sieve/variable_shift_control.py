#!/usr/bin/env python3
"""Exact row recovery for a variable Gaussian ordinate, plus small replays."""
from fractions import Fraction
from math import comb,gcd,isqrt
from itertools import product
from random import Random
from sympy import Poly, Symbol, ZZ, Rational

T=Symbol("T")


def times(A,B):
    a,b=A;c,d=B
    return a*c-b*d,a*d+b*c


def power(a,e):
    z=(1,0)
    for _ in range(e):z=times(z,a)
    return z


def norm(a):
    return a[0]*a[0]+a[1]*a[1]


def ceil_div(a,b):return -((-a)//b)


def eval_sign(K,e,x):
    return times(K,power((x.numerator,x.denominator),e))[1]


def intervals(K,e,Q):
    """All roots on [-4,4], to error <=1/(64 Q^2)."""
    left=Fraction(-4);s=eval_sign(K,e,left);out=set()
    for i in range(-31,33):
        right=Fraction(i,8);t=eval_sign(K,e,right)
        if not s:out.add(left)
        if not t:out.add(right)
        if s*t<0:
            l,r=left,right;a=s
            while r-l>Fraction(1,32*Q*Q):
                c=(l+r)/2;z=eval_sign(K,e,c)
                if not z:
                    l=r=c;break
                if a*z<0:r=c
                else:l=c;a=z
            out.add((l+r)/2)
        left=right;s=t
    return sorted(out)


def convergent(x,B):
    n,d=x.numerator,x.denominator
    pa,pb,qa,qb=0,1,1,0
    while d:
        a=n//d
        p,q=a*pb+pa,a*qb+qa
        if q>B:break
        pa,pb=pb,p;qa,qb=qb,q
        n,d=d,n-a*d
    assert 1<=qb<=B and gcd(pb,qb)==1
    assert abs(qb*x-pb)<=Fraction(1,B)
    return pb,qb


def roots_for_line(K,e,D,a,b,ell,qlo,qhi):
    q0=(-ell*pow(a,-1,b))%b if b>1 else 0
    p0=(ell+a*q0)//b
    l=ceil_div(qlo-q0,b);h=(qhi-q0)//b
    for c,d in ((q0-p0,b-a),(q0+p0,b+a)):
        if d>0:l=max(l,ceil_div(-c,d))
        elif d<0:h=min(h,c//(-d))
        elif c<0:return []
    if l>h:return []
    def chk(t):
        p,q=p0+a*t,q0+b*t
        return (p,q) if abs(p)<=q and gcd(p,q)==1 and times(K,power((p,q),e))[1]==D else None
    if h-l<=12:
        return [v for t in range(l,h+1) if (v:=chk(t)) is not None]
    z0,z1=(p0,q0),(a,b)
    cs=[comb(e,j)*times(K,times(power(z0,e-j),power(z1,j)))[1] for j in range(e+1)]
    cs[0]-=D
    U=Poly.from_list(cs[::-1],T,domain=ZZ)
    if U.is_zero:
        raise AssertionError("nonzero ordinate cannot vanish identically on a line")
    if U.degree()==0:return []
    out=[]
    for (lo,hi),_ in U.intervals(eps=Rational(1,4),inf=l,sup=h):
        low=ceil_div(int(lo.p),int(lo.q));high=int(hi.p)//int(hi.q)
        for t in range(low,high+1):
            q=q0+b*t;p=p0+a*t
            if abs(p)<=q and gcd(p,q)==1 and U.eval(t)==0:
                out.append((p,q))
    return out


def row(K,e,D,maxq):
    NK=norm(K)
    assert NK and D>0 and e in (3,4,5)
    L=isqrt(D*D//NK)
    L=max(1,L+int(L*L*NK<D*D))
    result=set();calls=0;Q=1
    while Q<=maxq:
        top=min(maxq,2*Q-1)
        if D*D <= NK*(2*top*top)**e:
            B=min(Q,max(1,isqrt(Q**e//L)))
            for r in intervals(K,e,Q):
                a,b=convergent(r,B)
                M=ceil_div(8*b*L,Q**(e-1))+ceil_div(2*Q,B)+1
                for ell in range(-M,M+1):
                    calls+=1
                    result.update(roots_for_line(K,e,D,a,b,ell,Q,top))
        Q*=2
    return result,calls


def primitive_literal(K,e,D,Q):
    return {(p,q)for q in range(1,Q+1)for p in range(-q,q+1)
            if gcd(p,q)==1 and times(K,power((p,q),e))[1]==D}


def disc(maxu):
    r=isqrt(maxu)
    for p in range(1,r+1):
        for q in range(isqrt(maxu-p*p)+1):
            if gcd(p,q)==1:yield p,q


def iroot(n,e):
    a,b=0,1
    while b**e<=n:b*=2
    while b-a>1:
        c=(a+b)//2
        if c**e<=n:a=c
        else:b=c
    return a


def search(D,X,offset=(1,0),accept=lambda t,n:True,solve_row=row):
    best=None
    cap=X//norm(offset)
    if D*D>=X:return best,[0,0,0]
    stats=[0,0,0]
    for e in (3,4,5):
        i,j=sorted({3,4,5}-{e})
        for a in disc(iroot(cap,e+i)):
            U=norm(a)
            V=min(iroot(cap//U**(e+i),j),iroot(cap//U**i,e+j))
            for b in disc(V):
                M=norm(b)
                C=times(offset,times(power(a,i),power(b,j)))
                if gcd(*C)!=1:continue
                if X < U**i*M**j:continue
                Z=C
                Q=isqrt(iroot(X//norm(Z),e))
                for unit in ((1,0),(0,1),(-1,0),(0,-1)):
                    K=times(unit,Z)
                    got,n=solve_row(K,e,D,Q)
                    stats[0]+=1;stats[1]+=n
                    for z in got:
                        if norm(z)<max(U,M):continue
                        t,v=times(K,power(z,e))
                        assert v==D
                        n=t*t+D*D
                        if t<=0 or n>X or gcd(t,D)>1 or not accept(t,n):continue
                        best=t if best is None else min(best,t)
                        stats[2]+=1
    return best,stats


def cubefull(n):
    if n<1:return False
    p=2
    while p*p<=n:
        j=0
        while n%p==0:
            n//=p;j+=1
        if j in (1,2):return False
        p+=1
    return n==1


def main():
    rng=Random(317221)
    planted=arbitrary=ops=0
    for e in (3,4,5):
        for _ in range(24):
            K=tuple(rng.randint(-7,7)for _ in range(2))
            if not norm(K):K=(1,0)
            Q=rng.randint(4,22)
            q=rng.randint(1,Q)
            a=rng.choice([p for p in range(-q,q+1) if gcd(p,q)==1])
            D=times(K,power((a,q),e))[1]
            if D<0:K=(-K[0],-K[1]);D=-D
            if D==0:continue
            found,c=row(K,e,D,Q)
            assert (a,q) in found
            assert found==primitive_literal(K,e,D,Q)
            planted+=1;ops+=c
        for _ in range(18):
            K=tuple(rng.randint(-13,13)for _ in range(2))
            if not norm(K):K=(1,0)
            D=rng.randint(1,200000)
            Q=rng.randint(4,22)
            found,c=row(K,e,D,Q)
            assert found==primitive_literal(K,e,D,Q),(K,e,D,Q,found)
            arbitrary+=1;ops+=c
    print(planted,"planted rows;",arbitrary,"random rows;",ops,"intercepts",flush=True)
    for e in (3,4,5):
        K=(2,-3);Q=97;p,q=25,97
        D=times(K,power((p,q),e))[1]
        if D<0:K=(-K[0],-K[1]);D=-D
        rr,cc=row(K,e,D,Q)
        assert (p,q) in rr
        assert rr==primitive_literal(K,e,D,Q)
    tiny=[(1,1000),(2,10000),(3,10000),(7,10000),(44,10000),
          (9,2197),(24,625),(38,3125),(161,50000),(19,100000),(505,400000),(1558,3570125),(2318,10440125)]
    for D,X in tiny:
        ref=next((t for t in range(1,isqrt(X-D*D)+1) if gcd(t,D)==1 and cubefull(t*t+D*D)),None)
        got,stats=search(D,X)
        assert ref==got,(D,X,ref,got)
        print(D,X,got,stats,flush=True)


if __name__=="__main__":main()
