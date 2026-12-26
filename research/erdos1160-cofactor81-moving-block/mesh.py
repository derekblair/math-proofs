from fractions import Fraction as Q
a=384; R=Q(13,300); m=1024; cutoff=Q(8,25)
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
M0=Q(549,100)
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
  ends.append((u**3,u*u,M0*q*q+Q(5,a*a)+Q(30,a**3)))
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



