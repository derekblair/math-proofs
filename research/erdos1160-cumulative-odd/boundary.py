"""Exact boundary comparisons for the cumulative odd-order sum."""
import hashlib,sys
from fractions import Fraction as F
from math import prod
raw=sys.stdin.buffer.read()
assert hashlib.sha256(raw).hexdigest()=="18f2473a8e76b4bf690504e6f5f07e8f924885cde70ba3a382235449414092ff"
rows=raw.decode().splitlines()
assert len(rows)==50000
for n in range(1,8192,2):
    field=rows[n-1].strip()
    assert field.isdecimal() and int(field)>0
def higman(m):
    z=(-3,-2,-1)[m%3]; r,d=(2*m+z)//3,(m-z)//3
    return (r*r*d+r*d)//2-d*d-r*r
dyadic=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289]
for m in range(14):
    total=sum(int(rows[n-1]) for n in range(1,2**m+1,2))
    low=dyadic[m] if m<=10 else 2**higman(m)
    assert total<=low
    print("TABLE",m,total,low,total==low)
def ppupper(p,a):
    if a<=2:return a
    return 1+sum(
        (3*(d//2+1) if d<a else 1)*
        prod((p**(d*(d+1)//2+j*d)-1)//(p-1) for j in range(1,a-d))
        for d in range(2,a+1))
for m in range(14,21):
    c=0
    for p in range(3,1<<((m+2)//3),2):
        if any(p%i==0 for i in range(2,p)):continue
        a=3
        while p**a<=2**m:
            assert ppupper(p,a)<2**(higman(m)-m-1),(m,p,a)
            c+=1; a+=1
    print("PRIMEPOWER",m,c)
# Difference between the pure cubic comparator and m+1 bits.
a,b,c=4117,75264,56448
def poly(m):return a*m**3-b*m**2-(c+169344)*m-169344
coef=(poly(21),3*a*21**2-2*b*21-c-169344,3*a*21-b,a)
assert all(x>0 for x in coef)
for z in range(4):assert poly(21+z)==sum(x*z**i for i,x in enumerate(coef))
print("PRIMEPOWER-TAIL",coef)
# (Higman Q - BNV98 upper)/m. Its derivative is increasing.
rho=F(84,53); assert 3**53>2**84
A=F(2,27)-1/(8*rho**2); B=F(4,9)+8/rho; C=98/rho+F(1,3)
start=A*237**2-B*237-C
assert start>1 and 2*A*237-B>0 and A>0
print("MIXED-TAIL",str(start),str(2*A*237-B))
