from fractions import Fraction as Q
a=2**12
rho=Q(9,250);u=1-2*rho;cut=Q(8,25);h=Q(121,288)
c0=Q(2,27);eps=Q(1,300)
# Small base BNV restricted to x = d/b.
x=cut/u
assert x<Q(1,2) and x*x*(x*x+h*(1-x)**2)**3<Q(148,1000)**3
alpha=Q(148,16000)
C=Q(4932,1000)
assert 4+2*cut+rho/4+Q(2,a)+(Q(9,8)+Q(3,a))/4<C
assert -Q(3,8)*u*u-4*alpha*u+2*C*rho<0
low=Q(1,16)+alpha+Q(9,a)+Q(2,a*a)+Q(2,a**3)
assert low<Q(37,500)
# Funded leading terms and independent losses including sharing.
assert 90**2<=2*a
F=lambda r:(2+2*cut)*r+1/(a*r)
r0=Q(33,1000)
lead=max((2+2*cut+2)/90,F(r0),F(rho)-4*r0*r0)
rest=rho*rho/4+2*rho/a+(Q(9,8)+Q(3,a))/(2*a)
loss=Q(6,a)+9*rho/a+Q(3,2*a*a)+Q(1,2*a)
assert lead+rest+loss<cut*cut
assert cut>rho and cut*cut*a>=32 and 15*a>2*rho*a+4
# Medium: preserve correlation on the large-head map error.
D=lambda r:r*(Q(4,9)-Q(20,9)*r+Q(325,108)*r*r)
Dp=lambda r:Q(4,9)-Q(40,9)*r+Q(325,36)*r*r
assert Dp(Q(1,10))>0 and -Q(40,9)+Q(325,18)*Q(1,10)<0
map2=lambda x:x*(x*x+Q(3,2)*(1-x)**2)**2
assert map2(Q(3,4))<Q(57,100)**2 and map2(Q(17,20))<Q(7,10)**2
assert Q(25,2)*Q(11,20)**2-9*Q(11,20)+Q(3,2)>0 and 25*Q(11,20)>9
gap=lambda x:c0-x*x*(1-x)/2
A=Q(27,1600)
assert 2*A>3*gap(Q(11,20))
small=A*u*u-gap(Q(11,20))*u**3
A=Q(7,640)
assert 2*A>3*gap(Q(3,4))
large0=Q(57,6400)
large1=A*u*u-gap(Q(3,4))*u**3
large2=max(Q(1,64)*Q(3,4)**2,Q(1,64)*u*u-gap(Q(17,20))*Q(3,4)**3)
worst=max(small,large0,large1,large2)
assert D(rho)-worst>eps
assert Q(53,5)*a*a+Q(9,2)*a+8<=11*a*a
clean=c0*a**3-a-3
for x in (Q(5,72)*a**3+2*a+2,Q(37,500)*a**3,
          Q(281,4000)*a**3+Q(7,8)*a*a+4*a+3,
          (c0-eps)*a**3+11*a*a): assert Q(clean-x,a*a)>Q(1,4)
assert Q(a*a,4)>a+2
print("funding leading",lead,"total including loss and share",lead+rest+loss)
print("low normalized",low)
print("medium cubic margin",D(rho)-worst,">",eps)
print("tail",a,"PASS")
