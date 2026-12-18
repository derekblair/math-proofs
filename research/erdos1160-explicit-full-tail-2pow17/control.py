from fractions import Fraction as Q
a=2**17
rho=Q(2,125)
u=1-2*rho
c0=Q(2,27); eps=Q(1,8500)
D=lambda r:r*(Q(4,9)-Q(20,9)*r+Q(325,108)*r*r)
Dp=lambda r:Q(4,9)-Q(40,9)*r+Q(325,36)*r*r
assert (Q(507,10))**3<=a and 362**2<=a and Q(4,5)*a-1>=6**6
assert Dp(Q(1,10))>0 and -Q(40,9)+Q(325,18)*Q(1,10)<0
assert Q(18,1014)>Q(21,3375)
E=Q(9,1014)*u*u-Q(7,3375)*u**3
assert D(rho)-max(E,Q(5,4*362))>eps
assert Q(53,5)*a*a+Q(9,2)*a+8<=11*a*a
print("medium cubic saving",D(rho)-E,"greater than",eps)
# Mark's four remaining lower-order terms, using d<=a, log2(a+1)<=a/16.
rest=lambda r,z: z/4+Q(2,a)+(Q(9,8)+Q(3,a))/(r*r)
assert rest(2,rho)<Q(1,2)
assert rest(724,rho)<Q(1,20)
assert Q(32,3)-3>Q(13,2) and 8-Q(5,4)>Q(13,2)
assert (Q(a,4)-9)*16>a+3 and (a-9)*4>a+3
z=Q(167,1000)
assert max(Q(1024,a),Q(10,362))<z*z
assert 5-2*z-Q(9,2)-Q(5,128)-Q(10,a)>Q(1,10)
assert 128**2>10
short=z*(1-z)/2+Q(26,a)
long=[]
for lo,hi,H,A,Z,lossden in (
 (Q(0),Q(1,100),Q(23,10),Q(27,10),Q(33,200),724),
 (Q(1,100),Q(7,500),Q(205,100),Q(245,100),Q(186,1000),1310),
 (Q(7,500),rho,Q(199,100),Q(239,100),Q(1956,10000),1835),
):
 if lo:
  assert lo*a>=lossden
  assert 2*(1-2*lo)+1/(lo*lo*a)+rest(lossden,hi)<H
 else: assert 2+Q(1,4)+rest(lossden,hi)<H
 assert A*hi<Z*Z and A>hi
 slack=A-2*Z-H-Q(5,lossden)-Q(10,a)
 assert slack>0 and slack*lossden**2>1
 U=1-2*hi
 assert U>2*Z and U*U-2*Z-8/A*Z*Z>0
 long.append(Z*U*(U-Z)/2+(H+2*Z)*hi**2)
 print("long",lo,hi,"funded slack",slack,"unfunded",long[-1])
assert max(short,*long)+Q(2,a*a)+Q(1,a**3)<Q(37,500)
assert Q(2*a+1,3)**2>=32*a and 15*a>2*rho*a+4
clean=c0*a**3-a-3
for x in (Q(5,72)*a**3+2*a+2,Q(37,500)*a**3,
          Q(281,4000)*a**3+Q(7,8)*a*a+4*a+3,
          (c0-eps)*a**3+11*a*a): assert Q(clean-x,a*a)>1
print("tail",a,"PASS")
