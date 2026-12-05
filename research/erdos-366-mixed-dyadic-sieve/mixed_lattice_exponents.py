"""Exact arithmetic controls for the mixed three-regime complexity proof.

This is not an implementation of fixed-dimensional integer programming or
the full mixed algorithm.
"""
from fractions import Fraction as F
from math import factorial, gcd, isqrt
from random import Random


def iroot(n, k):
    assert n >= 0 and k > 0
    lo, hi = 0, 1 << ((n.bit_length()+k-1)//k)
    while hi-lo > 1:
        mid=(lo+hi)//2
        if mid**k <= n: lo=mid
        else: hi=mid
    return lo


def powers(d,s):
    assert 1 <= s <= d+1
    L=(d+1)*(d+2*s)//2
    C=s*(d+1)-s*(s-1)//2
    alpha=(1-F(s*(2*d-s),2*L))/3
    beta=F(s,2*L)
    return L,C,alpha,beta


def exponent_control(d,s):
    L,C,alpha,beta=powers(d,s)
    theta=(F(2,9)-alpha+beta/3)/(F(5,9)-alpha+beta/3)
    u=F(1,3)+2*theta/3
    low=alpha+u*(F(1,3)-beta)+theta*(F(1,4)-alpha+beta)
    high=(1-u)/2+theta/4
    tail=F(1,3)-theta/12
    assert low==high==tail
    assert alpha/2>0 and 0<theta<1 and 0<u<1
    return L,C,alpha,beta,theta,u,tail


def f_series(A,B,delta,y,d):
    """f(y+h)=f(y) times a rational Taylor series."""
    G=B*y**3+delta
    a=[F(1)]
    c=[F(3*B*y*y,G),F(3*B*y,G),F(B,G)]
    for i in range(1,d+1):
        a.append(((c[i-1] if i<=3 else F(0)) -
                  sum(a[j]*a[i-j] for j in range(1,i)))/2)
    assert all(sum(a[j]*a[i-j] for j in range(i+1)) ==
               (F(1) if i==0 else c[i-1] if i<=3 else F(0))
               for i in range(d+1))
    return a


def check_box(A,B,delta,Q,y0,d,s,forced_h=None):
    X=max(A,B,B*(2*Q)**3+1)
    L,C,_,_=powers(d,s)
    P0=1+isqrt(B*Q**3//A)
    Cd=32*4**(d+1)
    D=d+s
    denominator=2*factorial(D)*(2*Cd*P0)**s
    H=min(Q//8,iroot(Q**C//denominator,L))
    if not H:
        return (False,0)
    assert F(factorial(D)*H**L*(2*Cd*P0)**s,Q**C)<=F(1,2)
    coeff=f_series(A,B,delta,y0,d)
    Pden=1<<((2*d+12)*(2*X).bit_length())
    f0=F(isqrt((B*y0**3+delta)*Pden**2//A),Pden)
    # Exact independent truncations of the rational coefficient times a
    # rational approximation to the square root.
    g=[(c*f0*Pden).__floor__()*F(1,Pden) for c in coeff]
    tests={0,H//2,H-1}
    if forced_h is not None:
        assert 0<=forced_h<H
        tests.add(forced_h)
    positives=0
    for h in sorted(tests):
        y=y0+h
        w=B*y**3+delta
        x=isqrt(w//A)
        positives+=int(x>0 and A*x*x==w)
        for j in range(s):
            approx=sum(g[i]*h**(i+j) for i in range(d-j+1))
            E=F(Cd*P0*H**(d+1),Q**(d-j+1))
            # Independent check contains actual real h^j f(y), not just the integer points.
            low,high=approx-E,approx+E
            assert high>=0 and A*high**2>=w*h**(2*j)
            assert low<=0 or A*low**2<=w*h**(2*j)
    return (True,positives)


def cf_pair(A,B,delta,X):
    """Positive p,q, both A p^3 and B q^3 <= X, A p^3 - B q^3 = delta."""
    Q=iroot(X//B,3)
    if not Q:
        return set()
    S=16*Q*Q
    ans=set()
    def check(p,q):
        if 0<q<=Q and p>0 and A*p**3<=X and A*p**3-B*q**3==delta:
            ans.add((p,q))
    for q in (1,2):
        w=B*q**3+delta
        if w>0:
            check(iroot(w//A,3),q)
    a,b=iroot(B*S**3//A,3),S
    p,pm,q,qm=1,0,0,1
    while b:
        c,a,b=a//b,b,a%b
        p,pm,q,qm=c*p+pm,p,c*q+qm,q
        if q>Q:
            break
        if q>=3:
            check(p,q)
    return ans


def main():
    assert exponent_control(20,12)==(462,186,F(7,33),F(1,77),F(10,241),F(87,241),F(159,482))
    assert F(159,482)<F(1,3)
    rng=Random(241203)
    checked=positives=0
    for d,s in [(2,1),(3,1),(7,4),(20,12)]:
        for _ in range(100):
            Q=1<<rng.randint(18,65)
            y0=Q+rng.randrange(Q//4)
            B=rng.choice([1,16,32,81,16*32,81*625])
            delta=rng.choice([-1,1])
            # Make a positive integral solution with x=1 at a known position;
            # high fixed dimension constants are intentional.
            A=B*(y0+3)**3+delta
            ok,pos=check_box(A,B,delta,Q,y0,d,s,3)
            checked+=ok; positives+=pos
            A=rng.randint(1,1<<40)
            ok,pos=check_box(A,B,delta,Q,y0,d,s)
            checked+=ok; positives+=pos
    assert checked>=700 and positives>=400
    cf_tests=positive_cf=0
    for A in range(1,70):
        for B in range(1,70):
            for d in (-1,1):
                X=2*10**5
                expected=set()
                for q in range(1,iroot(X//B,3)+1):
                    w=B*q**3+d
                    if not 0<w<=X:
                        continue
                    p=iroot(w//A,3)
                    if p>0 and A*p**3==w:
                        expected.add((p,q))
                assert cf_pair(A,B,d,X)==expected
                cf_tests+=1
                positive_cf+=sum(q>=3 for p,q in expected)
    print(checked,"exact thin-body remainder and volume controls;",positives,"positive box controls")
    print(cf_tests,"mixed signed cubic continued-fraction controls;",positive_cf,"positive q>=3")
    print("dimensions, powers, cutoffs, total exponent:",exponent_control(20,12))


if __name__=="__main__":
    main()
