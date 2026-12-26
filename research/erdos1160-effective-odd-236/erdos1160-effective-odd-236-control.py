from fractions import Fraction as F
from math import comb
rho,R,sigma=F(84,53),F(485,306),F(23,10)
assert 3**53>2**84 and 3**306<2**485 and 5**10>2**23
assert 35**10>2**51
primes=[5,7,11,13,17,19,23,29,31]
assert [q for q in range(5,35) if all(q%d for d in range(2,q))]==primes
assert all((q-1)%27 for q in primes)
def H(a):
    return F(8,5)*(F(a**3,8)+3*a*a+8*a+13)
def Q(m):
    return F(2,27)*m**3-F(4,9)*m*m
assert Q(200)>H(59)
c=[1907361,-96472296,-285574176,-441866936]
for a in [0,1,2,3]:
    assert (Q(rho*a+2)-H(a))*20098395==sum(c[i]*a**(3-i) for i in range(4))
shifted=[sum(c[i]*comb(3-i,j)*60**(3-i-j) for i in range(4-j)) for j in range(3,-1,-1)]
assert shifted==[1907361,246852684,8737249104,47113392904]
assert min(shifted)>0
for m in range(236,248):
    z=(-3,-2,-1)[m%3]
    r,d=(2*m+z)//3,(m-z)//3
    L=(r*r*d+r*d)//2-d*d-r*r
    # Pure odd prime-power comparator.
    assert L>F(m)**3/(8*rho**2)+F(m,3)
    # After peeling cofactors below 35.
    A=(m-F(51,10))//rho
    assert F(m)//sigma<=A
    W=A*R
    assert 0<=W<m
    bound=max(F(m)**3/sigma**2,W**3/rho**2+(m-W)**3/sigma**2)/8
    bound+=(8*A+279+F(1,3))*m
    assert L>bound
    print(m,A,(L-bound).__floor__())
print("ODD-236-COFACTOR-PEEL-PASS")
