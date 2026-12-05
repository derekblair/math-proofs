#!/usr/bin/env python3
"""Exact ideal-class/ramification controls in Q(sqrt(-5)), class number two."""
from fractions import Fraction as F
from itertools import product
from math import gcd,isqrt,lcm
from sympy import Matrix,factorint
from sympy.matrices.normalforms import hermite_normal_form
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,s):return tuple(s*x for x in a)
def mul(a,b):return (a[0]*b[0]-5*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conjugate(a):return (a[0],-a[1])
def dt(a,b):return a[0]*b[1]-a[1]*b[0]
def dot(a,b):return a[0]*b[0]+5*a[1]*b[1]
def N(a):return dot(a,a)
def H(vs):
    vs=[tuple(F(x)for x in v)for v in vs]
    d=lcm(*(x.denominator for v in vs for x in v))
    M=hermite_normal_form(Matrix([[int(d*v[j])for v in vs] for j in (0,1)]))
    return tuple(tuple(F(int(M[j,i]),d)for j in (0,1))for i in (0,1))
def ideal_mul(I,J):return H(mul(a,b)for a,b in product(I,J))
def ideal_conj(I):return H(conjugate(a)for a in I)
def ideal_N(I):return abs(dt(*I))
def inverse(I):return H(scale(u,1/ideal_N(I))for u in ideal_conj(I))
O=H([(1,0),(0,1)])
P=H([(2,0),(1,1)])
def ideal_pow(I,n):
    if n<0:return ideal_pow(inverse(I),-n)
    ans=O
    for _ in range(n):ans=ideal_mul(ans,I)
    return ans
def principal(w):return H([w,mul(w,(0,1))])
def contains(I,w):
    a,b=I;D=dt(a,b)
    return (dt(w,b)/D).denominator==(dt(a,w)/D).denominator==1
def shortest(I):
    a,b=I
    while True:
        if N(a)>N(b):a,b=b,a
        z=(2*dot(a,b)+N(a))//(2*N(a))
        if not z:return a
        b1=add(b,scale(a,-z))
        if N(b1)>=N(a):return a
        b=b1
def generator(I):
    z=shortest(I)
    if N(z)!=ideal_N(I):return None
    assert principal(z)==I
    return z
def prime_ideals(p):
    roots=[a for a in range(p)if (a*a+5)%p==0]
    if not roots:return (H([(p,0),(0,p)]),)
    return tuple(H([(p,0),(-a,1)])for a in roots)
def power(w,e):
    a=(1,0)
    for _ in range(e):a=mul(a,w)
    return a
def R(w,d,g,k):
    kk={};C=O;FF={j:O for j in range(k,2*k)}
    pset=set(factorint(N(w)))
    exceptional=set(factorint(10*g))
    for p in pset:
        for L in prime_ideals(int(p)):
            h=0;T=O
            while contains(U:=ideal_mul(T,L),w):T=U;h+=1
            if not h:continue
            kk[(int(p),L)]=h
            if h<k:
                assert p in exceptional
                C=ideal_mul(C,T)
                continue
            q,r=divmod(h,k)
            if r:FF[k+r]=ideal_mul(FF[k+r],L)
            FF[k]=ideal_mul(FF[k],ideal_pow(L,q-(r>0)))
    test=C
    for j,I in FF.items():test=ideal_mul(test,ideal_pow(I,j))
    assert test==principal(w)
    B={};alphas={}
    for j,I in FF.items():
        if (a:=generator(I)) is not None:B[j]=O
        else:
            B[j]=P
            a=generator(ideal_mul(I,P))
            assert a is not None
        alphas[j]=a
        assert contains(B[j],a)
        assert ideal_mul(principal(a),inverse(B[j]))==I
    J=C
    for j,T in B.items():J=ideal_mul(J,ideal_pow(T,-j))
    a=generator(J)
    assert a is not None
    w1=a
    for j,b in alphas.items():w1=mul(w1,power(b,j))
    assert w1 in (w,scale(w,-1))
    if w1!=w:a=scale(a,-1)
    return B,alphas,a,kk

def run():
    assert generator(P) is None and ideal_pow(P,2)==principal((2,0))
    count=nonprincipal=ramified=nonprimitive=0
    for k,t,D in product(range(2,6),range(1,179),range(1,80)):
        norm0=t*t+5*D*D
        if min(factorint(norm0).values())<k:continue
        g=gcd(t,D);d=D//g;w=t//g,d
        B,alpha,kap,kk=R(w,d,g,k)
        count+=1
        nonprincipal+=any(T==P for T in B.values())
        ramified+=any(p in (2,5)for p,_ in kk)
        nonprimitive+=g>1
    print(count,'exact ideal factorizations;',nonprincipal,'nonprincipal tuple classes;',ramified,'primitive ramified norm profiles;',nonprimitive,'nonprimitive input pairs')
    for e in [2,4,8,16,32]:
        Z=(2,1);t,d=power(Z,e);t,d=abs(t),abs(d)
        assert val(d,2)>=1 and gcd(t,d)==1 and min(factorint(t*t+5*d*d).values())>=2
        B,alphas,kap,_=R((t,d),d,1,2)
        print('ramified ordinate',e,'v2(D)',val(d,2),'k2 norm',t*t+5*d*d)
def val(n,p):
    assert n
    a=0
    while n%p==0:n//=p;a+=1
    return a
if __name__=='__main__':run()
