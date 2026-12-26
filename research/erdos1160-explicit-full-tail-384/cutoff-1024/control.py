from fractions import Fraction as Q
a=1024; rho=Q(29,500); z=Q(43,100); u=1-2*rho
c0=Q(2,27); eps=Q(1,230)
assert Q(1,16)+Q(1,16*256)+Q(4,256)<Q(1,10) # presentation record / m^2
assert 1+Q(1,2)+Q(1,2*256)+Q(1,10)+Q(1,4)<2
assert Q(49,2*256)<Q(1,4) and 4**3<=256**4
assert Q(4,5)*a-1>=256 and 10**3<=a and 32**2<=a
def mx(A,B,t):
 t=t if not B else min(t,A/(2*B))
 return A*t-B*t*t
# For 1/2<=x<=11/20 verify the large-block cubic exactly.
cb=Q(0)
m=256
for i in range(m//2,(Q(11,20)*m).__ceil__()):
 x=Q(i,m); X=min(Q(11,20),Q(i+1,m))
 for j in range(((1-x)*m).__ceil__()):
  w=Q(j,m); W=min(1-x,Q(j+1,m))
  A=max(Q(0),1-2*x-w*w+X*W); B=max(Q(0),1-X-W)
  cb=max(cb,(X*X*(1-X)+mx(A,B,min(X,W)))/2)
assert cb<c0
print("large-block bridge cubic",cb)
# Funding at d>=za.
assert 45**2<=2*a
gamma=Q(1,20)
F=lambda r:(2+2*z)*r+1/(a*r)
lead=max((4+2*z)/45,F(gamma),F(rho)-4*gamma*gamma)
rest=rho*rho/4+2*rho/a+(Q(9,8)+Q(3,a))/(2*a)
loss=Q(6,a)+9*rho/a+Q(3,2*a*a)+Q(1,2*a)
assert lead+rest+loss<z*z and z*z*a>=32 and z>rho
assert 15*a>2*rho*a+4
print("funded marks, errors and rank-sharing",lead+rest+loss)
# Small-head medium and four correlated large-head bounds.
D=lambda r:r*(Q(4,9)-Q(20,9)*r+Q(325,108)*r*r)
Dp=lambda r:Q(4,9)-Q(40,9)*r+Q(325,36)*r*r
assert Dp(Q(1,10))>0 and -Q(40,9)+Q(325,18)*Q(1,10)<0
h=Q(121,288)
assert h*(9*h-16)<0 and Q(1,4)*(Q(1,4)+h/4)**3<Q(225,1000)**3
g=lambda x:x*(x*x+Q(3,2)*(1-x)**2)**2
assert g(Q(3,4))<Q(57,100)**2 and g(Q(17,20))<Q(7,10)**2
assert Q(25,2)*Q(1,2)**2-9*Q(1,2)+Q(3,2)>0 and 25*Q(1,2)>9
S=Q(225,10000);G=c0-Q(1,16)
assert 2*S>3*G
e0=S*u*u-G*u**3
e1=Q(57,3200)*u*u
S=Q(7,320);G=c0-Q(9,128)
assert 2*S>3*G
e2=S*u*u-G*u**3
S=Q(1,32);G=c0-Q(867,16000)
e3=4*S**3/(27*G**2)
assert D(rho)-max(e0,e1,e2,e3)>eps
assert Q(18,5)*a*a+Q(9,2)*a+8<=4*a*a
print("middle cubic saving",D(rho)-max(e0,e1,e2,e3))
# Correlated low x,W envelope, maximizing V analytically on each cell.
m=512; B=rho/4+Q(2,a)+(Q(9,8)+Q(3,a))/4
mark=2+2*z+B
OVER=Q(2,a)+Q(2,a*a)+Q(2,a**3)
xhi=z/u
assert xhi<Q(1,2)
worst=Q(0); cell=None
for i in range((xhi*m).__ceil__()):
 x=Q(i,m); X=min(xhi,Q(i+1,m))
 tlo=Q(0) if x<=z else (1-z/x)/2
 # Upper-rational cube root of X^2.
 hi=m; lo=0
 while hi-lo>1:
  j=(lo+hi)//2
  if Q(j,m)**3>=X*X: hi=j
  else: lo=j
 root=Q(hi,m)
 Amax=X*X*(1-X)
 ends=[]
 for L,U,k,extra in ((Q(0),Q(1,50),mark+2,Q(0)),(Q(1,50),rho,mark,Q(1,a))):
  L=max(L,tlo)
  if L<=U:
   for t in (L,U):
    b=1-2*t;ends.append((b**3,b**2,k*t*t+extra+OVER))
 for j in range(((1-x)*m).__ceil__()):
  w=Q(j,m); W=min(1-x,Q(j+1,m))
  A=max(Q(0),1-2*x-w*w); B=max(Q(0),1-X-W)
  c=(Amax+mx(A,B,min(X,W)))/2
  f=root*(X*X+h*W*W)/10
  upper=max(c*p+f*q+r for p,q,r in ends)
  if upper>worst: worst,cell=upper,(i,j)
low=Q(367,5000)
assert worst<low
print("correlated low",worst,cell)
clean=c0*a**3-a-3
for x in (Q(5,72)*a**3+2*a+2, low*a**3,
          Q(281,4000)*a**3+Q(7,8)*a*a+4*a+3,
          (c0-eps)*a**3+4*a*a): assert Q(clean-x,a*a)>Q(1,4)
assert Q(a*a,4)>a+2
print("tail",a,"PASS")
