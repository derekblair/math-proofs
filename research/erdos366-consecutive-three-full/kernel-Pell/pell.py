"""Exact all-height conditional cubic subfamily check using Bennett–Walsh."""
from functools import lru_cache
from math import isqrt, gcd, lcm
from check import support


def multiply(a,b):
    c,d=a; e,f=b
    return c*e+3*d*f, c*f+d*e


def pell(k):
    a=(1,0); u=(2,1)
    while k:
        if k%2:
            a=multiply(a,u)
        u=multiply(u,u)
        k//=2
    return a


def direct_rank(e):
    """First k>0 with e | C_k, or None, from exact finite orbit."""
    assert e>1
    a,b=1,0
    k=0
    while True:
        a,b=(2*a+3*b)%e,(a+2*b)%e
        k+=1
        if a==0:
            return k
        if (a,b)==(1,0):
            return None


def mpow(p,k):
    a=(1,0); u=(2,1)
    while k:
        if k%2:
            c,d=multiply(a,u); a=c%p,d%p
        c,d=multiply(u,u); u=c%p,d%p
        k//=2
    return a


@lru_cache(maxsize=None)
def prime_rank(p):
    if p==2: return 1
    if p==3: return None
    # The norm-one group has order p-χ_p(3).
    order=p-(1 if pow(3,(p-1)//2,p)==1 else -1)
    d=2
    r=order
    while d*d<=r:
        if r%d==0:
            while r%d==0: r//=d
            while order%d==0 and mpow(p,order//d)==(1,0):
                order//=d
        d+=1
    if r>1:
        while order%r==0 and mpow(p,order//r)==(1,0):
            order//=r
    assert mpow(p,order)==(1,0)
    return order//4 if order%4==0 else None


@lru_cache(maxsize=None)
def rank(e):
    """First C_k divisible by the squarefree e, via prime ranks."""
    sp=support(e)
    assert sp is not None and e>1
    rs=[prime_rank(p) for p in sp]
    if any(r is None for r in rs):
        return None
    if len({r & -r for r in rs})>1:
        return None
    return lcm(*rs)


@lru_cache(maxsize=None)
def exponent_candidates(e):
    k=rank(e)
    if k is None:
        return None
    a,b=pell(k)
    assert a*a-3*b*b==1 and a%e==0
    w=a//e
    if isqrt(w)**2 != w:
        return None
    return k


def check(d):
    """All positive x≥2 with (x²+x+1)/3 square and x³−1=d³u²."""
    sp=support(d)
    assert sp is not None
    es=[1,2]
    for p in sp:
        if p%3==1:
            es += [e*p for e in es]
    out=[]
    for e in es:
        if e==1:
            continue # Cohn: no nontrivial C_k square.
        k=exponent_candidates(e)
        if k is None:
            continue
        w=pell(2*k-1)[1]
        x=(3*w-1)//2
        assert x*x+x+1==3*(pell(2*k-1)[0]//2)**2
        if x<2:
            continue
        q,r=divmod(x**3-1,d**3)
        if r==0 and isqrt(q)**2==q:
            out.append(x)
    return out


if __name__=='__main__':
    for k in range(1,101):
        c,w=pell(k)
        assert c*c-3*w*w==1 and c%2==int(k%2==0)
        if k%2:
            assert c%4==2
        j=k-1
        cj,wj=pell(j)
        assert pell(2*j+1)[1]==1+2*c*wj and gcd(c,wj)==gcd(2,wj)
    for e in range(2,1000):
        if support(e) is not None:
            assert rank(e)==direct_rank(e)
    assert rank(2)==1 and rank(7)==2 and rank(14) is None
    assert exponent_candidates(2)==1 and exponent_candidates(7)==2
    count=hits=0
    for d in range(1,10001):
        if support(d) is None:
            continue
        count+=1
        h=check(d)
        if h:
            print('hit',d,h)
            hits+=len(h)
    print('Pell-square branch: squarefree d<=10000:',count,
          'distinct e>1:', rank.cache_info().currsize,'hits:',hits)
