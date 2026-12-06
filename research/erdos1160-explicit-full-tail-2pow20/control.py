from fractions import Fraction as Q
from math import isqrt

a = 2**20
c0 = Q(2,27)
b = Q(9,125)
# Small-head cubic maxima, each an exact uniform bound on the proof's interval.
small = [Q(1,16), Q(29,49)**2/Q(16,3), Q(5,9)**2/Q(24,5),
         Q(13,25)**2/4, Q(3,5)**2*Q(2,5)/2]
assert max(small) == b and c0-b == Q(7,3375)
assert 1-4*Q(2,7)+2*Q(2,7)**2 == Q(1,49)
assert Q(2,5)**2 < 3*Q(3,5)**2/4
assert Q(3,5)**8 < Q(13,50)**3
assert Q(1,4)**2*Q(3,4)**6 < Q(1,4)**3
assert Q(13,50)+Q(121,288) < Q(7,10)
assert Q(4,5)*a-1 >= 6**6
print("both independent normalized BNV cubic caps PASS")

# Exact medium cubic deficit and excess; verify monotone derivative factors.
D=lambda u:u*(Q(4,9)-Q(20,9)*u+Q(325,108)*u*u)
Dp=lambda u:Q(4,9)-Q(40,9)*u+Q(325,36)*u*u
Dpp=lambda u:-Q(40,9)+Q(325,18)*u
lo=Q(3,250);hi=Q(1,10)
assert Dpp(hi)<0<Dp(hi)
assert D(lo)==Q(37639,7500000)>Q(1,200)
u=1-2*lo
E=lambda x:Q(7,1010)*x*x-Q(7,3375)*x*x*x
assert 101**3<=a and 2*Q(7,1010)>3*Q(7,3375)
assert E(u)==Q(3111626714,665771484375)<Q(24,5000)
assert Q(4,isqrt(a))==Q(1,256)<Q(24,5000)
assert Q(53,5)*a*a+Q(9,2)*a+8<=11*a*a
assert Q(1,200)-Q(24,5000)==Q(1,5000)
print("medium cubic excess", E(u), "saving", Q(1,5000))

# Short- and long-low allocation estimates, normalized by a^3 or r^2 a.
assert Q(1,32)<Q(9,50)**2
assert Q(9,50)*Q(41,50)/2==Q(369,5000)
assert 3*lo<Q(19,100)**2 and 3*Q(1,100)<Q(7,40)**2
assert Q(5,2*isqrt(a))+Q(10,a)<Q(1,100)
assert 2+Q(1,4)+lo/4+Q(1,100)<Q(23,10)
assert Q(3)-2*Q(19,100)-Q(23,10)-Q(1,100)==Q(31,100)
assert lo/4+Q(3,4)+Q(11,4*a)<1  # short mark lower-order terms
assert Q(11,4*a)+Q(3,4*a*a)<Q(1,100)  # long mark lower-order terms
assert Q(19,100)<=Q(49,100)
short=Q(369,5000)+Q(28,a)
old=Q(231,3200)+Q(53,200000)
new=Q(19,100)*Q(49,50)*Q(79,100)/2+Q(67,25)*lo*lo
outer=Q(2,a*a)+Q(1,a**3)
assert max(short,old,new)+outer < Q(37,500)
assert (Q(2*a+1,3))**2>=32*a
assert 15*a>2*lo*a+4
assert (16*4-3*4)*a-9*4-3-7*4*a>=a
assert Q(31,100)*(2*isqrt(a))**2*a>=a
print("low remainders at endpoint",*(str(x+outer) for x in [short,old,new]))

# All comparisons normalize to positive-slope affine tails plus
# nonpositive decreasing-magnitude inverse terms.
clean=c0*a**3-a-3
parts=(Q(5,72)*a**3+2*a+2,
       Q(37,500)*a**3,
       Q(281,4000)*a**3+Q(7,8)*a*a+4*a+3,
       (c0-Q(1,5000))*a**3+11*a*a)
for x in parts:
    margin=Q(clean-x,a*a)
    assert margin>1
    print("margin/a^2", margin)
assert a*a>2+a
print("full explicit tail",a,"PASS")
