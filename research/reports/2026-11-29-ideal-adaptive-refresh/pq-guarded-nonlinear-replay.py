#!/usr/bin/env python3
"""Exact finite Gold-graph and disclosure-scope replay; no system interaction."""
from fractions import Fraction as F
from itertools import product
def poly_mod(a,m):
    while a.bit_length()>=m.bit_length():
        a^=m<<(a.bit_length()-m.bit_length())
    return a

def gcd(a,b):
    while b:a,b=b,poly_mod(a,b)
    return a

def mul(a,b,poly):
    c=0
    while b:
        if b&1:c^=a
        b>>=1;a<<=1
        if a.bit_length()==poly.bit_length():a^=poly
    return c

def irr(p):
    n=p.bit_length()-1;x=2;v=x
    for i in range(1,n+1):
        v=mul(v,v,p)
        if i<=n//2 and gcd(v^x,p)!=1:return False
    return v==x


def trace(a,poly):
    z=0
    while True:
        z^=a
        b=mul(a,a,poly)
        break
    # Iterate each Frobenius conjugate exactly once.
    a=b
    for _ in range((poly.bit_length()-1)-1):
        z^=a
        a=mul(a,a,poly)
    assert z in (0,1)
    return z

def fwht(v):
    v=list(v);step=1
    while step<len(v):
        for i in range(0,len(v),2*step):
            for j in range(i,i+step):
                a,b=v[j],v[j+step];v[j],v[j+step]=a+b,a-b
        step*=2
    return v

field_counts=0
for r,poly in [(3,0x0b),(5,0x25),(7,0x83),(9,0x211)]:
    assert irr(poly)
    Q=1<<r
    traces=[trace(a,poly) for a in range(Q)]
    c3=[mul(x,mul(x,x,poly),poly) for x in range(Q)]
    assert len(set(c3))==Q
    for b in range(Q):
        v=fwht((-1)**traces[mul(b,z,poly)] for z in c3)
        if not b:assert v==[Q]+[0]*(Q-1)
        else:
            assert max(map(abs,v))==2**((r+1)//2)
            assert all(z*z in (0,2*Q) for z in v)
            assert sum(z!=0 for z in v)==Q//2
        field_counts+=len(v)

# Literal nonlinear projection over F_32: five raw output coords, plus three cube coords.
r=5;poly=0x25;N=1<<8;SEED=1<<r
pads=[x|((mul(x,mul(x,x,poly),poly)&7)<<r) for x in range(SEED)]
assert len(set(pads))==SEED
def skew(x):return x^((x<<1)&255) # invertible upper unipotent linear map
modes=[pads,[x^7 for x in pads],[skew(x) for x in pads],[skew(x)^93 for x in pads]]
worst=F(0);maps=0
for labels in product(range(2),repeat=len(modes)):
    beta=F(0)
    for k in range(2):
        modes_k=[dist for dist,label in zip(modes,labels) if label==k]
        if not modes_k:continue
        cnt=[0]*N
        for dist in modes_k:
            for x in dist:cnt[x]+=1
        out=fwht(cnt)
        bias=F(max(map(abs,out[1:])),out[0])
        assert bias<=F(1,4)
        beta+=F(len(modes_k),len(modes))*bias*bias
    worst=max(worst,beta);maps+=1
# If arbitrary readout can use unmasked seed, a retained parity is visible.
for bit in range(2):
    S=[u for u in pads if u&1==bit];v=[0]*N
    for x in S:v[x]+=1
    out=fwht(v)
    assert abs(out[1])==out[0]

M=100*15*8759*2**256
assert M<2**280
assert M*(2**233-1)>=2**512-1
s=281;field_poly=(1<<s)|(1<<9)|(1<<4)|(1<<1)|1
assert irr(field_poly)
assert s<=512<=2*s
print('Gold trace/Walsh coefficients',field_counts,'all toy outer maps',maps,
      'toy worst squared bias',worst,'matched bits/width and degree-281 modulus exact')
