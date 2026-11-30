from fractions import Fraction as Q
from math import comb, factorial
from functools import lru_cache

A = Q(1,6)
Ar = Q(40824830,100000000)
LO, HI = Q(3141592653,10**9), Q(3141592654,10**9)
# Elementary interval constants, certified independently with series.
def atan_partial(z,j):
    return sum((-1)**i*z**(2*i+1)/(2*i+1) for i in range(j))
assert LO<16*atan_partial(Q(1,5),14)-4*atan_partial(Q(1,239),15)
assert 16*atan_partial(Q(1,5),15)-4*atan_partial(Q(1,239),14)<HI
LOG2LO=Q(693147,10**6)
assert 2*sum(Q(1,3)**(2*i+1)/(2*i+1) for i in range(8))>LOG2LO
R2LO=Q(707106781,10**9)
assert R2LO**2<Q(1,2)
C1, C2 = Q(229,400), Q(5429,5000)
root2pi = Q(797884562,10**9)
assert Q(2)/LO < root2pi**2
assert (3*Q(590818,10**6))**2 > HI
assert Ar**2>A

def ceil(a):
    return -(-a.numerator//a.denominator)

@lru_cache(maxsize=None)
def angular_error_n(n):
    J=16
    # Integrate the positive binomial series termwise; bound the tail
    # by 1/(n^J (1-1/n)) over an interval of width at most 1.
    s=sum(Q(comb(2*j,j),4**j*n**j)*(1-R2LO/Q(2**j))/(2*j+1) for j in range(J))
    s+=Q(1,n**(J-1)*(n-1))
    return min(Q(590818,10**6),2*root2pi*s)

def angular_error(t):
    return angular_error_n(max(2,ceil(t*t/A)))

def moment(j):
    # Integral of [1+v^2(2 log(v)-1)]^j on [0,1].
    return sum(Q(comb(j,k)*comb(k,b)*2**b*(-1)**(k-b)*(-1)**b*factorial(b),
        (2*k+1)**(b+1)) for k in range(j+1) for b in range(k+1))
M=[moment(i) for i in range(7)]
assert M[:3]==[Q(1),Q(4,9),Q(352,1125)]

def patience(z):
    # Upper bound for e^{-z}, z >= 0, reciprocal of polynomial <= e^z.
    out=Q(1)
    term=Q(1)
    for j in range(1,11):
        term=term*z/j
        out+=term
    return 1/out

@lru_cache(maxsize=None)
def Lbox(low,high):
    z=low**2
    p=sum((-1)**j*z**j*M[j]/factorial(j) for j in range(7))
    return min(C1,root2pi*high*p)

def check_tail():
    # If s>=3 then n>=22. For r<=3/5 the Poisson side L(r)
    # increases on that interval (1-2r^2 H>=0); use its endpoint.
    h=angular_error(Q(6)/HI)
    assert h<Q(48,100)
    assert patience(Q(9))<Q(1,1000)
    assert C1+Lbox(Q(3,5), Q(3,5))+Ar*(2+h)<2
    assert C2+Ar*(1+h+patience(Q(9,25))+Q(1,1000))<2

def check_grid():
    # Cover 0<=r<=s<=3. Bisect both axes only where the interval bound needs it.
    scale=40
    count=3*scale
    u=[Q(i,scale) for i in range(count+1)]
    stack=[(u[i],u[i+1],u[j],u[j+1],0) for i in range(count) for j in range(i,count)]
    worst=Q(0)
    seen=0
    splits=0
    dmax=0
    while stack:
        rl,rh,sl,sh,depth=stack.pop()
        if rl>sh:
            continue
        tl,th=2*(rl+sl)/HI,2*(rh+sh)/LO
        rr,ss=rl**2,sl**2
        common=6*th**2
        endpoint=min(max(Q(1),2*patience(LOG2LO*tl**2)),
                     patience(rr+rr**2/common)+patience(ss+ss**2/common))
        bound=min(C2,Lbox(rl,rh)+Lbox(sl,sh))+Ar*(1+angular_error(tl)+endpoint)
        if bound<2:
            worst=max(worst,bound)
            seen+=1
            dmax=max(dmax,depth)
            continue
        if depth>=12:
            raise AssertionError((float(rl),float(sl),float(bound),depth))
        rm,sm=(rl+rh)/2,(sl+sh)/2
        stack.extend((l,h,ll,hh,depth+1) for l,h in ((rl,rm),(rm,rh)) for ll,hh in ((sl,sm),(sm,sh)))
        splits+=1
    assert seen>0
    print(f"{seen} terminal boxes, {splits} splits, max depth {dmax}; upper bound <= {ceil(worst*100000000)}/100000000")

if __name__ == "__main__":
    check_tail()
    check_grid()
