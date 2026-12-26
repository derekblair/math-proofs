from fractions import Fraction as F
assert 3**53 > 2**84 and 3**5 < 2**8
rho=F(84,53)
cubic=F(2,27)-1/(8*rho*rho)
quadratic=8/rho+F(4,9)
assert cubic==F(4117,169344) and quadratic==F(930048,169344)
f=lambda m: 4117*m*m-930048*m-47416320
assert f(268)<0<f(269)==311005
assert 4117*(2*269+1)-930048>0
for a in range(3,10):
    m=(5*3**a-1).bit_length()
    if a<=4:
        hi=a*3**(a**3//8)+(a==4)
    else:
        hi=sum(3**(d*a*(a-d)//2+d*d) for d in range(1,a+1))
    lower=(2*m**3-12*m*m)//27
    if a==6:
        assert m==12
        r,d=7,5
        assert (r*r*d+r*d)//2-d*d-r*r==66
        assert (2*13**3-12*13*13)//27>=66
        lower=66
    assert 2**lower>hi,(a,m,lower,hi)
    print(a,m,lower,hi.bit_length())
# Check the rational polynomial identity for the tail, with five points
# sufficient to verify two known polynomials of degree at most four.
A,B,C,D,E=1907361,-11854080,-60472152,97123984,47640640
for x in [-2,-1,0,1,2]:
    u=rho*x
    lhs=(x-2)*(F(2,27)*(u**3-12*u-16)-F(8,5)*x)-F(x**4,5)
    assert lhs==F(A*x**4+B*x**3+C*x*x+D*x+E,20098395)
b=[A,4*A*10+B,6*A*10**2+3*B*10+C,4*A*10**3+3*B*10**2+2*C*10+D,A*10**4+B*10**3+C*10**2+D*10+E]
assert b==[1907361,64440360,728322048,2960900944,2191195280]
assert all(x>0 for x in b)
print("ODD-269-AND-3-PRIME-FAMILY-PASS")

p5=F(23,10)
R=F(485,306)
assert 3**306<2**485
assert 5**10>2**23 and 7**5>2**14 and 7**100<2**281
def higman(m):
    z=(-3,-2,-1)[m%3]
    r,d=(2*m+z)//3,(m-z)//3
    return (r*r*d+r*d)//2-d*d-r*r
def envelope(m,A):
    W=A*R
    assert W<m
    return max(F(m)**3/p5**2,W**3/rho**2+(m-W)**3/p5**2)/8
for m in range(248,269):
    L=higman(m)
    assert L>F(m)**3/(8*rho**2)+F(m,3)
    A=(m-F(14,5))//rho
    assert (F(m)//p5)<=A
    pref=8*A+279+F(1,3)
    if m==249:
        assert A==155
        assert 3**A*7 < 2**m < 3**A*11
        assert L>envelope(m,A-1)+pref*m
        U=A*R+F(281,100)
        assert L>(A**3*R+F(281,100))/8+pref*U
    else:
        assert L>envelope(m,A)+pref*m
print("ODD-248-PEELED-VALID")
