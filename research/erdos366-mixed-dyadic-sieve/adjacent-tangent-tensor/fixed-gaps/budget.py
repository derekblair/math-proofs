from math import gcd
from fractions import Fraction as Q
den=1200
checks=0
for g in range(den//3+1,2*den//3+1):
    for a in range((2*den-3*g)//2+1):
        p=a+g+max(0,3*min(a,g)-den)
        assert p<=den
        checks+=1
print("squarefull hard-box grid",checks)

def vals(X,k,e=0,v=1):
    j=k+e
    if e==k:
        return {v}
    out=set()
    i=1
    while v*i**j<=X:
        out.update(vals(X,k,e+1,v*i**j))
        i+=1
    return out

hits=0
for k in range(2,6):
    z=vals(15000,k)
    for ell in [-171,-64,-27,-5,-1,1,5,27,64,171]:
        for x in tuple(z):
            y=x+ell
            if y not in z:continue
            g=gcd(x,y)
            n=abs(ell)
            for t in range(2,g+1):
                if g%t==0:
                    # Every opposite variable-pair gcd has its power
                    # dividing this literal endpoint gcd.
                    if any(g%t**j==0 for j in range(k,2*k)):
                        assert n%t==0
            hits+=1
print("literal fixed-gap ordered pairs",hits)
