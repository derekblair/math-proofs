from fractions import Fraction as Q
a=2**18
c0=Q(2,27);dc=Q(7,3375);c=Q(121,72)
rho=Q(27,2000);z=Q(191,1000);u=1-2*rho
assert c*(9*c-16)<0
assert Q(3,5)**2*(Q(3,5)**2+c*Q(2,5)**2)**3<Q(9,20)**3
assert 1+Q(6,25)+Q(4,25*16)==Q(5,4)
assert Q(4,5)*a-1>=6**6
D=lambda t:t*(Q(4,9)-Q(20,9)*t+Q(325,108)*t*t)
Dp=lambda t:Q(4,9)-Q(40,9)*t+Q(325,36)*t*t
assert Dp(Q(1,10))>0 and -Q(40,9)+Q(325,18)*Q(1,10)<0
E=Q(9,20*64)*u*u-dc*u**3
assert 2*Q(9,20*64)>3*dc
assert max(E,Q(5,4*512))<Q(24,5000)
assert D(rho)>Q(28,5000)
assert Q(53,5)*a*a+Q(9,2)*a+8<=11*a*a
# Uniform mark error and short regime.
assert 2**18+1<2**19 and 19<a//16
assert rho/4+Q(2,a)+Q(9,8*4)+Q(3,4*a)<Q(1,2)
assert Q(32,3)-3>Q(13,2) and 8-Q(5,4)>Q(13,2)
assert (Q(a,4)-9)*16>a+3 and (a-9)*4>a+3
assert Q(1,32)<Q(9,50)**2
short=Q(369,5000)+Q(26,a)
# Long regime.
assert rho/4+Q(2,a)+Q(9,8*4*a)+Q(3,4*a*a)<Q(1,20)
assert Q(27,10)*rho<z*z
assert Q(5,1024)+Q(10,a)<Q(1,100)
assert Q(27,10)-2*z-Q(23,10)-Q(1,100)==Q(1,125)
assert Q(1,125)*4*a*a>a
assert u*u-2*z-Q(80,27)*z*z>0
long=z*u*(u-z)/2+(Q(23,10)+2*z)*rho*rho
outer=Q(2,a*a)+Q(1,a**3)
assert max(short,long)+outer<Q(37,500)
assert ((Q(2*a+1,3))**2)>=32*a and 15*a>2*rho*a+4
clean=c0*a**3-a-3
terms=(Q(5,72)*a**3+2*a+2,Q(37,500)*a**3,
       Q(281,4000)*a**3+Q(7,8)*a*a+4*a+3,
       (c0-Q(4,5000))*a**3+11*a*a)
for x in terms: assert Q(clean-x,a*a)>1
print("BNV small <= 9/20, large <= 5/4; exact")
print("medium deficit",D(rho),"small error",E)
print("low short",short+outer,"long",long+outer)
print("tail",a,"PASS")
