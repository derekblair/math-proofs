from fractions import Fraction as Q
a=2**15
rho=Q(29,2000);u=1-2*rho
v=Q(11,20); h=Q(121,288);c0=Q(2,27)
small=v*v*(1-v)/2
assert small==Q(1089,16000)>Q(1,16)
g=lambda x:(x*x+(1-x)**2)**2/(8*(1-x))
assert g(Q(2,7))<Q(1,16) and g(Q(1,2))==Q(1,16)
assert -12*Q(1,2)+10>0
assert (1-v)**2-3*v*v/4<0 and Q(3,2)*(1-v)<1
assert h*(9*h-16)<0 and v*v*(v*v+h*(1-v)**2)**3<Q(27,100)**3
assert 2*Q(121,72)<=4 and 4**3<=256**4
assert 32**3<=a and 181**2<=a
D=lambda r:r*(Q(4,9)-Q(20,9)*r+Q(325,108)*r*r)
Dp=lambda r:Q(4,9)-Q(40,9)*r+Q(325,36)*r*r
assert Dp(Q(1,10))>0 and -Q(40,9)+Q(325,18)*Q(1,10)<0
E=max(Q(27,3200)*Q(4,5)**2,Q(27,3200)*u*u-(c0-small)*Q(4,5)**3)
eps=Q(1,2400)
assert D(rho)-max(E,Q(1,181))>eps
assert Q(53,5)*a*a+Q(9,2)*a+8<=11*a*a
print("cubic deficit",D(rho),"net small",E,"large",Q(1,181))
B=lambda r,z:z/4+Q(2,a)+(Q(9,8)+Q(3,a))/(r*r)
assert B(2,rho)<Q(1,2)
assert Q(32,3)-3>Q(13,2) and 8-Q(5,4)>Q(13,2)
assert (Q(a,4)-9)*16>a+3 and (a-9)*4>a+3
Zshort=Q(178,1000)
assert Q(1024,a)<Zshort**2
bounds=[]
for r,eta,A,H,jcoef in ((128,Q(1),Q(5),Q(9,2),Q(2)),
                         (181,Q(3,2),Q(7,2),Q(301,100),Q(1)),
                         (271,Q(2),Q(285,100),Q(246,100),Q(4,9))):
 assert 2+jcoef+B(r,rho)<H and A*eta/181<Zshort**2
 s=A-2*Zshort-H-Q(5,r)-Q(10,a)
 assert s>0 and s*r*r>1
short=Zshort*(1-Zshort)/2+Q(26,a)
long=[]
for lo,hi,H,A,Z,r in ((Q(0),Q(11,1000),Q(226,100),Q(267,100),Q(172,1000),362),
 (Q(11,1000),Q(13,1000),Q(222,100),Q(265,100),Q(186,1000),362),
 (Q(13,1000),rho,Q(214,100),Q(256,100),Q(193,1000),425)):
 assert max(Q(362),lo*a)>=r
 J=Q(1,4) if not lo else min(Q(1,4),1/(lo*lo*a))
 assert 2*(1-2*lo)+J+B(r,hi)<H
 s=A-2*Z-H-Q(5,r)-Q(10,a)
 assert s>0 and s*r*r>1
 assert A*hi<Z*Z
 U=1-2*hi
 assert U>2*Z and U*U-2*Z-8/A*Z*Z>0
 long.append(Z*U*(U-Z)/2+(H+2*Z)*hi**2)
 print("long",lo,hi,"slack",s,"unfunded",long[-1])
assert max(short,*long)+Q(2,a*a)+Q(1,a**3)<Q(37,500)
assert Q(2*a+1,3)**2>=32*a and 15*a>2*rho*a+4
clean=c0*a**3-a-3
for x in (Q(5,72)*a**3+2*a+2,Q(37,500)*a**3,
          Q(281,4000)*a**3+Q(7,8)*a*a+4*a+3,
          (c0-eps)*a**3+11*a*a): assert Q(clean-x,a*a)>1
print("tail",a,"PASS")