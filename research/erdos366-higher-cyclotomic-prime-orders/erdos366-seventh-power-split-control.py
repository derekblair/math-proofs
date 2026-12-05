from fractions import Fraction as F
from math import isqrt

def phi(t):
    return sum(t**i for i in range(7))

low=[]
for n in range(2,2000):
    for s in (-1,1):
        A=16*n**3+8*s*n*n+6*n+5*s
        x=256*phi(s*n)
        assert x-A*A==140*n*n+196*s*n+231
        assert (A+1)**2-x==32*n**3+(16*s-140)*n*n+(12-196*s)*n+10*s-230
        if n<7:
            q=phi(s*n)
            u=isqrt(q)
            assert u*u<q<(u+1)**2
            low.append((s*n,q,u))
        else:
            assert A*A<x<(A+1)**2
print('short signed cases',low)

for a in range(-11,12):
    for b in range(1,12):
        t=F(a,b)
        if t in (-1,1): continue
        u=(t-1)/(t+1)
        C=7*phi(t)*(1-u)**6
        assert C==49+245*u*u+147*u**4+7*u**6
        X=49/u**2
        assert 49**2*C/u**6==X**3+245*X**2+7203*X+16807

for x in range(-100,101):
    X=4*x-83
    assert X**3+245*X**2+7203*X+16807==64*(x**3-x*x-800*x+8359)

a,b,c=245,7203,16807
disc=a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
assert 16*disc==2**16*7**10
for p,n in [(3,5),(13,8)]:
    assert disc%p
    assert 1+sum((y*y-x**3-a*x*x-b*x-c)%p==0 for x in range(p) for y in range(p))==n
print("Reciprocal quotient, minimal-model map and exact good point counts passed.")

def low_odd_factor(Q):
    p=2
    while p*p<=Q:
        v=0
        while Q%p==0: Q//=p;v+=1
        if p!=7 and v%2:return p
        p+=1
    return Q if Q>1 and Q!=7 else 0

for t in range(-40,41):
    if abs(t)<2:continue
    P=low_odd_factor(phi(t))
    assert P and P%7==1 and pow(t,7,P)==1 and t%P!=1
print('78 signed exact split witnesses passed.')
