#!/usr/bin/env python3
"""Complete tiny search through ideal classes and offset tuples in Q(sqrt(-5))."""
from functools import lru_cache
from itertools import product
from math import gcd,isqrt
import imaginary_quadratic_ideal_control as I

def factor(n):
    ans={}
    p=2
    while p*p<=n:
        a=0
        while n%p==0:n//=p;a+=1
        if a:ans[p]=a
        p+=1
    if n>1:ans[n]=1
    return ans

def literal(D,X,k):
    return {t for t in range(1,isqrt(X-5*D*D)+1)
              if min(factor(t*t+5*D*D).values())>=k}if X>=5*D*D else set()

def iroot(B,k):
    if B<1:return 0
    a,b=1,2
    while b**k<=B:b*=2
    while b-a>1:
        m=(a+b)//2
        if m**k<=B:a=m
        else:b=m
    return a

@lru_cache(None)
def factors_in_ideal(B,budget):
    if budget<1:return ()
    out=[]
    for x in range(isqrt(budget)+1):
        c=isqrt((budget-x*x)//5)
        for y in range(1 if x==0 else -c,c+1):
            if B==I.P and (x-y)%2:continue
            out.append((I.N((x,y)),(x,y)))
    return tuple(sorted(out))

def valuation(n,p):
    e=0
    while n%p==0:n//=p;e+=1
    return e

@lru_cache(None)
def offset_choices(p,k):
    P=I.prime_ideals(p)
    out=[]
    for h in product(range(k),repeat=len(P)):
        C=I.O
        for j,L in zip(h,P):C=I.ideal_mul(C,I.ideal_pow(L,j))
        out.append(C)
    return tuple(out)

def search(D,X,k):
    if X<=5*D*D:return set(),(0,0,0)
    found=set();branches=nonprincipal=rows=0
    J=tuple(range(k,2*k))
    classes=[]
    for BB in product((I.O,I.P),repeat=k):
        T=I.O
        for j,B in zip(J,BB):T=I.ideal_mul(T,I.ideal_pow(B,-j))
        suffix=[1]*(k+1)
        for m in range(k-1,-1,-1):
            suffix[m]=suffix[m+1]*(4 if BB[m]==I.P else 1)**J[m]
        classes.append((BB,T,suffix))
    for g in range(1,D+1):
        if D%g:continue
        d,Y=D//g,X//(g*g)
        if Y<=5*d*d:continue
        exceptional=tuple(sorted(factor(10*g)))
        for CC in product(*(offset_choices(p,k)for p in exceptional)):
            C=I.O
            for C0 in CC:C=I.ideal_mul(C,C0)
            if I.ideal_N(C)>Y:continue
            for BB,T,suffix in classes:
                J0=I.ideal_mul(C,T);n=I.ideal_N(J0)
                if n*suffix[0]>Y:continue
                branches+=1
                kap=I.generator(J0)
                if kap is None:
                    nonprincipal+=1;continue
                def rec(j,cur,nn):
                    nonlocal rows
                    if j==k:
                        rows+=1
                        if abs(cur[1])!=d or cur[0]==0 or cur[0].denominator!=1:return
                        # Global unit may change sign, and absolute t is allowable by symmetry.
                        t0=abs(int(cur[0]))
                        if gcd(t0,d)!=1:return
                        norm=t0*t0+5*d*d
                        assert norm==nn and norm<=Y
                        for p in exceptional:
                            v=2*valuation(g,p)+valuation(norm,p)
                            if 0<v<k:return
                        found.add(g*t0)
                        return
                    B=BB[j];e=J[j]
                    lim=iroot(int(Y//(nn*suffix[j+1])),e)
                    for N,z in factors_in_ideal(B,lim):
                        rec(j+1,I.mul(cur,I.power(z,e)),nn*N**e)
                rec(0,kap,n)
    return found,(branches,nonprincipal,rows)

def run():
    suites=[(1,85),(2,190),(3,250),(4,210),(5,240),(6,375),(7,500),(9,560),
            (10,1300),(11,970),(14,2900),(21,4200),(36,6900)]
    counts=[]
    for k in [2,3,4]:
        branches=nonprincipal=rows=positive=negative=solutions=0
        for D,X in suites:
            R,m=search(D,X,k);L=literal(D,X,k)
            assert R==L,(k,D,X,R,L)
            u,v,w=m;branches+=u;nonprincipal+=v;rows+=w
            positive+=bool(R);negative+=not R;solutions+=len(R)
        counts.append((k,positive,negative,solutions,branches,nonprincipal,rows))
        print('k positive negative answers branches nonprincipal_rejections rows:',*counts[-1],flush=True)
    print('total',tuple(sum(r[j]for r in counts)for j in range(1,7)),flush=True)
if __name__=='__main__':run()
