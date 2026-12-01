from fractions import Fraction as Q
a=256; rho=Q(3,100); cut=Q(8,25); U=1-3*rho
c0=Q(2,27)
assert Q(63,10)**3<=a and Q(19,25)*(a-1)>193
assert U*a>=Q(123,20)**3
assert 1+Q(3,2)+Q(3,2)*cut+Q(3,4)*rho+Q(9,2*a)+Q(1,a)+Q(21,64)+Q(7,4*a)<Q(84,25)
assert Q(84,25)*rho+Q(9,a)+21*rho/a+Q(1,2*a)+Q(3,2*a*a)<Q(3,2)*cut*cut
assert cut*cut*a/2-1>=3*rho+Q(5,a)
assert 3*cut>Q(3,2)*rho+Q(1,2*a)
D=lambda r:2*r/3-Q(7,2)*r*r+Q(23,4)*r**3
Dr=lambda r:Q(2,3)-7*r+Q(69,4)*r*r
assert Dr(Q(2,25))>0 and -7+Q(69,2)*Q(2,25)<0
S=Q(53,3150);G=c0-Q(1,16)
assert 2*S>3*G*U
excess=max(S*U*U-G*U**3,(Q(2,25)-c0)*U**3)
Qb=Q(9,4)*U*U+Q(5,6)
midgap=(D(rho)-excess)*a+Q(2,9)-Qb-Q(32,3*a)-Q(12,a*a)
assert midgap>0
lowgap=(c0-Q(37,500))*a+Q(2,9)-Q(5,3*a)-Q(6,a*a)
assert lowgap>0
print("middle normalized margin",midgap,"low normalized margin",lowgap)
a=256; R=Q(3,100); m=1024; cutoff=Q(8,25)
B=lambda hi:hi/4+Q(2,a)+(Q(9,8)+Q(3,a))/4
def up_root(x,p,k,m):
 lo=0;hi=m
 while hi-lo>1:
  j=(lo+hi)//2
  if Q(j,m)**k>=x**p:hi=j
  else:lo=j
 return Q(hi,m)
Xmax=cutoff/(1-3*R)
assert Xmax<Q(1,2)
M0=Q(84,25)
worst=Q(0); wc=None
def mx(A,B,t):
 t=t if not B else min(t,A/(2*B))
 return A*t-B*t*t
for i in range((Xmax*m).__ceil__()):
 x=Q(i,m);X=min(Xmax,Q(i+1,m));base=X*X*(1-X)
 flux=up_root(X,2,3,m)/Q(123,20)
 ends=[]
 lo=max(Q(0),(1-cutoff/x)/3) if x else Q(0)
 for q in (lo,R):
  u=1-3*q
  ends.append((u**3,u*u,M0*q*q+Q(2,a*a)+Q(2,a**3)))
 if not ends: continue
 for j in range(((1-x)*m).__ceil__()):
  w=Q(j,m);W=min(1-x,Q(j+1,m));A=1-2*x-w*w;B1=max(Q(0),1-X-W)
  V=min(X,W);F=flux*(X*X+Q(121,288)*W*W);C=X*X
  T=min(V,2*F/C)
  n0=mx(max(Q(0),A+C),B1,T)
  n1=(V if A>=0 else T) if not B1 else max(T,min(V,A/(2*B1)))
  val=max(n0,A*n1-B1*n1*n1+2*F) if T<V else n0
  c=(base+val)/2
  Z1=1-x-w
  comm=min(Q(1,2),(W+V)*Z1+Z1*Z1/2)+Q(1,400)
  P=Q(1,2)-x*x/4+comm+Q(11,100)+(Q(1,250) if x>=Q(1,25) else Q(49,400))
  q=max(c*a1+P*a2/a+e for a1,a2,e in ends)
  if q>worst:worst=q;wc=(i,j)
print("low",worst,wc,flush=True)
assert worst<Q(37,500)



print("full r>=2 tail a>=256 PASS")
