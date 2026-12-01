from fractions import Fraction as F
from math import gcd,isqrt

def phi5(t):
    return sum(t**i for i in range(5))

for b in range(1,11):
    for a in range(-15,16):
        t=F(a,b)
        if t == -1: continue
        u=(t-1)/(t+1)
        assert 5*phi5(t)*(1-u)**4==25+50*u*u+5*u**4
        X=5*u*u
        # If V^2=25+50u^2+5u^4, (5uV)^2 is this value.
        assert X**3+50*X*X+125*X==25*u*u*(25+50*u*u+5*u**4)
        x=X+17
        assert x**3-x*x-708*x+7412==X**3+50*X*X+125*X

for z in range(-25,26):
    rhs=(10*z-25)*(-4*z*z+10*z-5)
    X=17-10*z
    assert 25*rhs==X**3-X*X-83*X-88

for a,b,mods in ((50,125,((-1,32),(-5,32))),(-100,2000,((2,16),(10,16)))):
    for d,m in mods:
        R={(d*M**4+a*M*M*Z*Z+(b//d)*Z**4)%m
           for M in range(m) for Z in range(m) if gcd(gcd(M,Z),m)==1}
        assert R.isdisjoint({n*n%m for n in range(m)})
        print('descent',a,b,d,m,sorted(R))

for p,n in ((3,2),(11,16)):
    assert (16*125**2*(50**2-4*125))%p!=0
    assert 1+sum((y*y-x**3-50*x*x-125*x)%p==0
                 for x in range(p) for y in range(p))==n
    print('good reduction',p,n)

special=[]
for t in range(-3000,3001):
    if abs(t)<2: continue
    Q=phi5(t)
    if isqrt(Q)**2==Q: special.append(t)
    assert not (Q%5==0 and isqrt(Q//5)**2==Q//5)
assert special==[3]
print('direct signed quartic square checks',special)
