"""Exact length-25 affine evaluation code screen."""
from math import comb
n=25
def C(a,b):
    return comb(a,b) if 0<=b<=a else 0
def K(i,x):
    return sum((-1)**j*C(x,j)*C(n-x,i-j) for j in range(i+1))
def check(J,expected):
    E=[(n-2*j)**2 for j in J]
    R=[]
    for a in range(256):
        for b in range(256-a):
            left=255-a-b
            q,r=divmod(256*n-n*n-E[0]*a-E[1]*b-E[3]*left,E[2]-E[3])
            if not r and 0<=q<=left:
                R.append((a,b,q,left-q))
    for i,wanted in zip(range(0,n+1,2),expected):
        f=[K(i,s)+K(i,n-s) for s in J]
        top=K(i,0)+K(i,n)
        R=[r for r in R if (m:=top+sum(x*y for x,y in zip(f,r)))>=0 and not m%512]
        assert len(R)==wanted
        print(J,i,len(R))
    return R
assert not check((7,10,11,12),(1948,1948,121,0))
