#!/usr/bin/env python3
"""Exact universal collision-free root certificate for normalized C32 tapes.
No SymPy or external input. Polynomials in ascending coefficient order.
Negative controls exercise odd-field exceptional prime checks."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm
from collections import Counter

WORDS = (
    "20101201021021210210102102120121",
    "10101201210102102012102101020120",
)
PAIRS = tuple((i, j) for i in range(32) for j in range(i+2, 32, 2))
FINAL_TESTS = (
    (0,-1,0,-1), (1,-1,1,1), (0,1,-1,0), (1,-1,-1,0),
    (0,0,0,-1), (0,0,0,1), (0,0,1,0), (0,1,0,0),
)
ZERO_TESTS = ((0, 0, 0, 0), (1, 0, 0, 0))

def trim(a):
    a=list(a)
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)

def add(a, b):
    c=[0]*max(len(a),len(b))
    for i,x in enumerate(a):
        c[i]+=x
    for i,x in enumerate(b):
        c[i]+=x
    return trim(c)

def scale(a, c):
    return trim(x*c for x in a)

def mul(a, b):
    if not a or not b:
        return ()
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return trim(c)

def divmod_poly(a,b,p):
    assert b
    q=[0]*max(0,len(a)-len(b)+1)
    inv=pow(b[-1],-1,p) if p else 1/Fraction(b[-1])
    while len(a)>=len(b):
        j=len(a)-len(b)
        c=a[-1]*inv
        if p:
            c%=p
        q[j]=c
        a=add(a,(0,)*j+scale(b,-c))
        if p:
            a=trim(x%p for x in a)
    return trim(q),a

def bezout(polys,p=0):
    red = (lambda a:trim(int(x)%p for x in a)) if p else (lambda a:a)
    g=()
    coef=[]
    for f in polys:
        a,b=g,red(f)
        s,t,u,v=(1,),(),(),(1,)
        while b:
            q,r=divmod_poly(a,b,p)
            a,b=b,r
            s,t=t,red(add(s,scale(mul(q,t),-1)))
            u,v=v,red(add(u,scale(mul(q,v),-1)))
        g=a
        coef=[red(mul(s,c)) for c in coef]+[u]
    if g:
        m=pow(g[-1],-1,p) if p else 1/Fraction(g[-1])
        g=red(scale(g,m))
        coef=[red(scale(c,m)) for c in coef]
    # Exact certificate validation, independent multiplication and addition.
    s=()
    for f,c in zip(polys,coef):
        s=add(s,mul(f,c))
    assert red(s)==g
    return g,tuple(coef)

def prime_divisors(n):
    a=[]
    d=2
    while d*d<=n:
        if n%d==0:
            a.append(d)
            while n%d==0:
                n//=d
        d += 1 if d==2 else 2
    if n>1:
        a.append(n)
    return a

def strip_factors(a):
    a=trim(a)
    if not a:
        return a,0,0
    x=y=0
    while a[0]==0:
        a=a[1:];x+=1
    while sum(a)==0:
        # Synthetic division by X-1, integer and monic.
        r=[0]*(len(a)-1)
        r[-1]=a[-1]
        for i in range(len(a)-3,-1,-1):
            r[i]=a[i+1]+r[i+1]
        assert a==mul(tuple(r),(-1,1))
        a=tuple(r);y+=1
    return a,x,y

@lru_cache(maxsize=None)
def exclusion(polys):
    """Certified sufficient test: no common z other than 0/1 in any field
    where 2 is nonzero. A None return is NOT treated as infeasibility."""
    if not polys:
        return None
    g,co=bezout(polys)
    if g!=(1,):
        return None
    D=lcm(*(c.denominator for u in co for c in u))
    main=tuple(tuple(int(D*c) for c in u) for u in co)
    s=()
    for f,c in zip(polys,main):
        s=add(s,mul(f,c))
    assert s==(D,)
    residues=[]
    for p in prime_divisors(D):
        if p==2:
            continue
        gp,cp=bezout(polys,p)
        # Strip 0 and 1 roots using actual modular polynomial division.
        if not gp:
            return None
        gp0=gp
        a=b=0
        while gp[0]==0:
            gp=gp[1:];a+=1
        while sum(gp)%p==0:
            gp,r=divmod_poly(gp,(p-1,1),p)
            assert not r
            b+=1
        if gp!=(1,):
            return None
        target=(0,)*a+(1,)
        for _ in range(b):
            target=mul(target,(-1,1))
        s=()
        for f,c in zip(polys,cp):
            s=add(s,mul(f,c))
        w=add(s,scale(target,-1))
        assert all(x%p==0 for x in w), (p,polys,gp0)
        residues.append((p,a,b,tuple(x//p for x in w),cp))
    check=D
    for p in [2]+[v[0] for v in residues]:
        while check%p==0:
            check//=p
    assert check==1
    return D,main,tuple(residues)

def trace(word,coord,r):
    """Direct exact formal affine evaluation, no monodromy/suffix source."""
    powers=((0,0,1),(0,1,0),(0,1,1))[coord]
    shifts=((0,1,0),(0,0,1),(0,1,0))[coord]
    a={0:r} if r else {}
    out=[]
    for j,label in enumerate(word):
        out.append(a)
        k=int(label); d=powers[k]; c=shifts[k]
        if j%2:
            a={n-d:v for n,v in a.items()}
            if c:
                a[-d]=a.get(-d,0)-c
        else:
            a={n+d:v for n,v in a.items()}
            if c:
                a[0]=a.get(0,0)+c
        a={n:v for n,v in a.items() if v}
    assert a==out[0]
    return out

def normalize_difference(a,b):
    d=dict(a)
    for j,x in b.items():
        d[j]=d.get(j,0)-x
    d={j:x for j,x in d.items() if x}
    if not d:
        return ()
    coeff=tuple(d.get(i,0) for i in range(min(d),max(d)+1))
    coeff,_,_=strip_factors(coeff)
    return scale(coeff,-1) if coeff[-1]<0 else coeff

@lru_cache(maxsize=None)
def rows(c):
    w,*starts=c
    forms=[trace(WORDS[w],d,r) for d,r in enumerate(starts)]
    answer=set()
    for i,j in PAIRS:
        row=tuple((p,) if (p:=normalize_difference(a[i],a[j])) else () for a in forms)
        if not dead(row):
            answer.add(row)
    return tuple(sorted(answer))

def dead(st):
    return any(exclusion(u) is not None for u in sorted(st,key=len))

def merge(a,b):
    return tuple(tuple(sorted(set(x+y))) for x,y in zip(a,b))

def verify():
    assert len(PAIRS)==240
    assert exclusion(((2,1),(1,1))) is not None
    assert exclusion(((1,1),(4,1))) is None # characteristic 3 at -1
    assert exclusion(((1,2),(2,1))) is not None # only char 3; root 1 excluded
    assert exclusion(((1,0,1),(1,1,1))) is not None
    r0,r1=map(rows,ZERO_TESTS)
    print('initial collision signatures',len(r0),len(r1),flush=True)
    bad=set()
    for a,b in product(r0,r1):
        s=merge(a,b)
        if not dead(s):
            bad.add(s)
    tally=Counter()
    for s in sorted(bad):
        for test in FINAL_TESTS:
            if all(dead(merge(s,a)) for a in rows(test)):
                tally[test]+=1
                break
        else:
            raise AssertionError(('frontier state',s))
    print('exact surviving zero-root paired obstructions:',len(bad))
    print('final tests used:', sorted(tally.items()))
    print('PASS every odd field triple has a simple root using 0,+1,-1')
    return r0,r1,bad,tally

if __name__=='__main__':
    verify()
