#!/usr/bin/env python3
"""End-to-end exact small fixed-k Gaussian ordinate control."""
from itertools import product
from math import gcd,isqrt
from random import Random
import sympy as S
from projective_lattice_control import mul,power,dot,local,saturate,gauss,det,scale,add

def finite_lattice(K,e,D,R):
    """Independent exact integer line-range scan for the small-k controls."""
    if gcd(dot(K,K),D)!=1:return set()
    out=set()
    for rows in product(*(local(K,e,int(p),int(a)) for p,a in S.factorint(D).items())):
        a,b=(1,0),(0,1)
        for row in rows:a,b=saturate((a,b),row)
        a,b=gauss(a,b)
        M=abs(det(a,b))
        assert D<=e*M and 3*dot(a,a)**2<=4*M*M
        B=2*R*(isqrt(dot(a,a))+1)//M
        for j in range(-B,B+1):
            base=scale(b,j)
            limits=[]; impossible=False
            for u,v in zip(a,base):
                if u==0:
                    if abs(v)>R:impossible=True
                    continue
                if u<0:u,v=-u,-v
                limits.append((-((R+v)//u),(R-v)//u))
            if impossible:continue
            for k in range(max(lo for lo,hi in limits),min(hi for lo,hi in limits)+1):
                z=add(base,scale(a,k))
                assert max(map(abs,z))<=R
                if gcd(dot(z,z),D)==1 and mul(K,power(z,e))[1]==D:out.add(z)
    return out



def integer_root(x,k):
    l,h=0,1
    while h**k<=x:h*=2
    while h-l>1:
        m=(h+l)//2
        if m**k<=x:l=m
        else:h=m
    return l

def naive_full(n,k):
    p=2
    while p*p<=n:
        a=0
        while n%p==0:n//=p;a+=1
        if 0<a<k:return False
        p+=1
    return n==1

def offsets(p,k):
    if p==2:return ((1,0),(1,1))
    if p%4==3:return ((1,0),)
    for a in range(1,isqrt(p)+1):
        b=isqrt(p-a*a)
        if a*a+b*b==p:
            return ((1,0),)+tuple(power((a,s*b),h) for s in (-1,1) for h in range(1,k))
    raise AssertionError(p)

def gaussian_options(B):
    return [(a,b)for a in range(1,isqrt(B)+1) for b in range(isqrt(B-a*a)+1)]

def solve(D,X,k):
    if D*D>=X:return None
    ff={int(p):int(h) for p,h in S.factorint(D).items()}
    units=((1,0),(0,1),(-1,0),(0,-1))
    ans=None
    for H in product(*(range(h+1)for h in ff.values())):
        gg={p:h for p,h in zip(ff,H) if h}
        if any(p%4==3 and 2*h<k for p,h in gg.items()):continue
        g=1
        for p,h in gg.items():g*=p**h
        d,Y=D//g,X//(g*g)
        for CC in product(*(offsets(p,k)for p in gg)):
            C=(1,0)
            for c in CC:C=mul(C,c)
            for e in range(k,2*k):
                E=[j for j in range(k,2*k)if j!=e]
                B=Y//dot(C,C)
                if B<1:continue
                for ZZ in product(*(gaussian_options(integer_root(B,e+j))for j in E)):
                    M=max(dot(z,z)for z in ZZ)
                    K=C
                    for z,j in zip(ZZ,E):K=mul(K,power(z,j))
                    h=dot(K,K)
                    if h*M**e>Y:continue
                    R=isqrt(integer_root(Y//h,e))
                    for unit in units:
                        u=mul(K,unit)
                        for z in finite_lattice(u,e,d,R):
                            if dot(z,z)<M:continue
                            t,r=mul(u,power(z,e));assert r==d
                            n=t*t+d*d
                            if t<=0 or n>Y or gcd(t,d)>1:continue
                            accept=True
                            for p,v in gg.items():
                                a=n;b=2*v
                                while a%p==0:a//=p;b+=1
                                if b<k:accept=False;break
                            if accept:ans=min(g*t,ans)if ans is not None else g*t
    return ans

def run():
    rng=Random(8520)
    total=valid=nonprimitive=0
    for k in range(2,9):
        controls={(D,D*D+rng.randrange(100,1200))for D in range(1,17)}
        for z in [(1,2),(2,3)]:
            for j in [k,k+1,min(2*k-1,k+2)]:
                t,d=map(abs,power(z,j))
                if t and d and t*t+d*d<450000:
                    controls.add((d,t*t+d*d))
        for z in [(1,2),(2,3),(0,1),(1,1)]:
            for D in range(1,4):
                t,d=map(abs,power(z,k))
                if t and d:
                    X=(t*t+d*d)*D*D
                    if X<200000:controls.add((D*d,X))
        for d,x in sorted(controls):
            expected=next((t for t in range(1,isqrt(x-d*d)+1)if naive_full(t*t+d*d,k)),None)
            ans=solve(d,x,k)
            assert expected==ans,(k,d,x,expected,ans)
            total+=1
            if ans is not None:
                valid+=1
                nonprimitive+=gcd(ans,d)>1
        print('k',k,'controls',len(controls),flush=True)
    print(total,'end-to-end cases,',valid,'positive,',nonprimitive,'nonprimitive minima',flush=True)
if __name__=='__main__':run()
