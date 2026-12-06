from math import isqrt
from fractions import Fraction as F
rho=F(84,53)
assert 3**53>2**84
small={2:2,3:5,4:14,5:51,6:267,7:2328,8:56092,9:10494213,10:49487367289}
special={(3,5):67,(3,6):504,(3,8):1396077}
used=set()
def E(m):
    z=(-3,-2,-1)[m%3]
    r,d=(2*m+z)//3,(m-z)//3
    return (r*r*d+r*d)//2-d*d-r*r
def upper(p,a):
    total=1
    for d in range(2,a+1):
        c=1
        for j in range(a-d):
            R=d*(d+1)//2+j*d
            c*=(p**R-1)//(p-1)
        total+=c
    return total
for m in range(2,60):
    if m>=11 and E(m)>F(m)**3/(8*rho*rho)+F(m,3):continue
    L=small.get(m,1<<E(m) if m>=6 else 0)
    for a in range(3,m*53//84+1):
        p=3
        while p**a<=2**m:
            if all(p%q for q in range(2,isqrt(p)+1)):
                U=upper(p,a)
                if U>=L:
                    assert (p,a) in special and special[p,a]<L
                    used.add((m,p,a))
            p+=2
assert used=={(8,3,5),(10,3,6),(13,3,8)}
print("ODD-PRIME-POWER-ALL-EXPONENTS-PASS")
