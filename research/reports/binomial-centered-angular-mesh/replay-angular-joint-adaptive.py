#!/usr/bin/env python3
"""Adaptive real-rectangle guard with polynomial moments and coupled rate."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt

A=Q(1,6); Ar=Q(40824830,10**8)
LO,HI=Q(3141592653,10**9),Q(3141592654,10**9)
LOG2LO=Q(693147,10**6)
C=Q(29,50)
ROOT2PI=Q(797884562,10**9)
DEN=10**9
R2LO=Q(707106781,10**9)

def atan(z,j):
    return sum((-1)**i*z**(2*i+1)/(2*i+1) for i in range(j))
assert LO<16*atan(Q(1,5),14)-4*atan(Q(1,239),15)
assert 16*atan(Q(1,5),15)-4*atan(Q(1,239),14)<HI
assert 2*sum(Q(1,3)**(2*i+1)/(2*i+1) for i in range(8))>LOG2LO
assert R2LO**2<Q(1,2)<Q(707106782,10**9)**2
assert Q(2)/LO<ROOT2PI**2
assert (3*Q(590818,10**6))**2>HI
assert Ar**2>A

def ceil(x): return -(-x.numerator//x.denominator)
def sqrt_lo(x): return Q(isqrt((x.numerator*DEN**2)//x.denominator),DEN)
def reciprocal_sqrt_hi(x): return 1/sqrt_lo(x)
def exp_recip(z):
    v=out=Q(1)
    for j in range(1,13):
        v=v*z/j
        out+=v
    return 1/out
@lru_cache(None)
def h(n):
    # Convexity of v -> (1-v^2/n)^(-1/2) gives a four-panel
    # trapezoid upper bound on the defining centered error integral.
    J=4
    r2hi=Q(707106782,10**9)
    total=reciprocal_sqrt_hi(1-Q(1,2*n))+reciprocal_sqrt_hi(1-Q(1,n))
    for j in range(1,J):
        v=(r2hi*(J-j)+j)/J
        total+=2*reciprocal_sqrt_hi(1-v*v/n)
    return min(Q(590818,10**6),ROOT2PI*(1-R2LO)*total/J)

def moments(N):
    d=12
    raw=[Q(2)]+[-Q(4,k*(k-1)*(k-2)) for k in range(3,d)]
    raw += [-Q(2,(d-1)*(d-2))]
    from math import lcm
    den=lcm(*(v.denominator for v in raw))
    coeff=[int(v*den) for v in raw]
    p=[1]; out=[]
    for j in range(N+1):
        out.append(sum(Q(c,den**j*(2*j+i+1)) for i,c in enumerate(p)))
        new=[0]*(len(p)+len(coeff)-1)
        for i,c in enumerate(p):
            for k,v in enumerate(coeff):
                new[i+k]+=c*v
        p=new
    return out
M=moments(8)
@lru_cache(None)
def L(l,r):
    if l>=Q(3,2):
        return C
    z=l*l
    P=sum((-1)**j*z**j*M[j]/factorial(j) for j in range(9))
    return min(C,ROOT2PI*r*P)

def envelope(rl,rh,sl,sh):
    tl=2*(rl+sl)/HI
    th=2*(rh+sh)/LO
    n=max(2,ceil(tl*tl/A))
    case_rate=min(Ar,th/sqrt_lo(Q(n)))
    # If th happens to be zero, E=2 is the right limit and rate=0.
    if th:
        t=6*th*th
        rr,ss=rl*rl,sl*sl
        E=min(max(Q(1),2*exp_recip(LOG2LO*tl*tl)),exp_recip(rr+rr*rr/t+2*rr**3/(45*th**4))+exp_recip(ss+ss*ss/t+2*ss**3/(45*th**4)))
    else:
        E=Q(2)
    return L(rl,rh)+L(sl,sh)+case_rate*(1+h(n)+E)

def compact():
    todo=[(Q(0),Q(3),Q(0),Q(3),0)]
    terminals=skipped=0
    worst=Q(0)
    max_depth=0
    while todo:
        rl,rh,sl,sh,d=todo.pop()
        if rl>sh:
            skipped+=1
            continue
        B=envelope(rl,rh,sl,sh)
        if B<2:
            terminals+=1
            worst=max(worst,B)
            max_depth=max(max_depth,d)
        else:
            assert d<24,(rl,rh,sl,sh,float(B))
            if rh-rl>=sh-sl:
                m=(rl+rh)/2
                todo += [(rl,m,sl,sh,d+1),(m,rh,sl,sh,d+1)]
            else:
                m=(sl+sh)/2
                todo += [(rl,rh,sl,m,d+1),(rl,rh,m,sh,d+1)]
    print('compact',terminals,'skipped',skipped,'depth',max_depth,'safe upper',ceil(worst*10**8),'/ 100000000')

def tail():
    n=max(2,ceil((Q(6)/HI)**2/A))
    hn=h(n)
    tail=exp_recip(Q(9))
    assert tail<Q(1,1000)
    assert 2*C+Ar*(1+hn+exp_recip(Q(16,25))+tail)<2
    # One-dimensional adaptive tail in r, using E<=1 and s>=3.
    todo=[(Q(0),Q(4,5),0)]; cnt=0
    while todo:
        l,r,d=todo.pop()
        B=C+L(l,r)+Ar*(1+hn+min(Q(1),exp_recip(l*l)+tail))
        if B<2:
            cnt+=1
        else:
            assert d<20,(l,r,float(B))
            m=(l+r)/2
            todo += [(l,m,d+1),(m,r,d+1)]
    print('tail',cnt)
if __name__=='__main__':
    compact()
    tail()
