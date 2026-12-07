#!/usr/bin/env python3
"""Exact local controls for general quadratic projective chart lifting."""
from itertools import product
from random import Random
def val(n,p):
    assert n
    t=0
    while n%p==0:n//=p;t+=1
    return t
def mul(a,b,A):return (a[0]*b[0]-A*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def Q(a,A):return a[0]**2+A*a[1]**2
def power(a,e,A):
    r=(1,0)
    for _ in range(e):r=mul(r,a,A)
    return r
def chart(c,x):return (x,1) if c==0 else (1,x)
def locally(A,K,e,p,a,L):
    vk=val(Q(K,A),p)
    E=2*L-vk
    if E<0 or E%e:return set()
    n=E//e
    v=val(e,p)+L-n
    if v<0:return set()
    h=a+L
    b0=max(n+1,v+1,L+1)
    H=b0+v
    # Here even the ordinary good-prime roots are found by literal scan.
    g=max(h,n+1)if h<=H else H
    hits=set()
    for c,r0 in product((0,1),range(p**g)):
        if c==1 and r0%p:continue
        def f(r):return mul(K,power(chart(c,r),e,A),A)[1]
        def df(r):
            return mul(K,mul(power(chart(c,r),e-1,A),(e,0)if c==0 else(0,e),A),A)[1]
        if val(Q(chart(c,r0),A),p)!=n or f(r0)%p**min(H,h):continue
        if h<=H:
            hits.add((c,r0,p**g));continue
        r=r0
        for b in range(b0,h-v):
            assert f(r)%p**(b+v)==0 and val(df(r),p)==v
            digit=-(f(r)//p**(b+v))*pow(df(r)//p**v,-1,p)%p
            r+=digit*p**b
        assert f(r)%p**h==0 and val(Q(chart(c,r),A),p)==n
        hits.add((c,r%p**(h-v),p**(h-v)))
    return hits
def check(A,K,e,p,a,L):
    h=a+L
    vk=val(Q(K,A),p);E=2*L-vk
    horiz=locally(A,K,e,p,a,L)
    if E<0 or E%e:assert not horiz;return (0,0)
    n=E//e
    hh=max(h,n+1)
    H2={}
    for c,r,m in horiz:H2.setdefault((c,m),set()).add(r)
    # Scan all normalized slopes mod p^hh literally, with a nonunit-norm stratum.
    rows=planted=0
    for c,r in product((0,1),range(p**hh)):
        if c==1 and r%p:continue
        z=chart(c,r)
        F=mul(K,power(z,e,A),A)[1]
        x=F%p**h==0 and val(Q(z,A),p)==n
        y=any(c==cc and r%m in rr for (cc,m),rr in H2.items())
        assert x==y,(A,K,e,p,a,L,c,r,horiz)
        rows+=1;planted+=x
    return rows,planted
def run():
    rng=Random(511)
    controls=set()
    for A,p,e in product([1,2,3,5,6,7,11],[2,3,5,7],range(2,10)):
        for i in range(2):
            K=(rng.randint(1,77),rng.randint(-73,73))
            controls.add((A,K,e,p,1+i,i))
        for c,x in product((0,1),range(6)):
            if c==1 and x%p:continue
            z=chart(c,x);n=val(Q(z,A),p);L=e*n
            a=1 if n else (4 if p==2 else 3)
            if p**max(a+L,n+1)>25000:continue
            r=power((z[0],-z[1]),e,A)
            controls.add((A,r,e,p,a,L))
        # Extra huge ordinate precisions for actual lifting at the weighted ramified chart.
        if p==2:
            for L0 in (1,2):
                z=(1,0)
                K=(p**L0,0)
                a=7-L0
                controls.add((A,K,e,p,a,L0))
    rows=positive=bad=lifted=0
    for A,K,e,p,a,L in sorted(controls):
        r,b=check(A,K,e,p,a,L);rows+=r;positive+=b
        if b and L:bad+=1
        n=(2*L-val(Q(K,A),p))//e
        v=val(e,p)+L-n
        if b and L and a+L>max(n+1,v+1,L+1)+v:lifted+=1
    print(len(controls),'chart inputs;',rows,'literal residues;',positive,'positive residues;',bad,'positive scaled profiles;',lifted,'positive scaled high lifts')
if __name__=='__main__':run()
