from fractions import Fraction as Q
a=384
r=Q(6,125);u=1-2*r;h=Q(121,288)
c0=Q(2,27); eps=Q(1,123)
v=Q(7,20)
assert Q(29,4)**3<=a and Q(4,5)*a-1>=256
assert u*a>=7**3
assert 1+Q(1,2)+Q(1,2*256)+Q(1,10)+Q(1,4)<Q(19,10)
assert v*v*(v*v+h*(1-v)**2)**3<Q(3,20)**3
F=lambda x:x*x*(1-x)/2+(1-x)**3/8
assert v>Q(1,3) and F(Q(3,5))==Q(2,25) and F(1)<Q(2,25)
S=Q(3,145);G=c0-Q(1,16)
assert 2*S>3*G
small=S*u*u-G*u**3;large=(Q(2,25)-c0)*u**3
D=lambda r:r*(Q(4,9)-Q(20,9)*r+Q(325,108)*r*r)
Dp=lambda r:Q(4,9)-Q(40,9)*r+Q(325,36)*r*r
assert Dp(Q(1,10))>0 and -Q(40,9)+Q(325,18)*Q(1,10)<0
assert D(r)-max(small,large)>eps
assert (Q(29,10)*u*u+Q(3,5))*a*a+Q(9,2)*a+8<=3*a*a
print("exact medium saving",D(r)-max(small,large))
a=384; R=Q(6,125); m=1024; nb=240
B=lambda hi:hi/4+Q(2,a)+(Q(9,8)+Q(3,a))/4
def up_root(x,p,k,m):
 lo=0;hi=m
 while hi-lo>1:
  j=(lo+hi)//2
  if Q(j,m)**k>=x**p:hi=j
  else:lo=j
 return Q(hi,m)
def root_bound(hi,lo):
 rest=hi*hi/4+2*hi/a+(Q(9,8)+Q(3,a))/(2*a)
 loss=Q(6,a)+9*hi/a+Q(3,2*a*a)+Q(1,2*a)
 term=min(2*hi,1/(a*lo)) if lo else 2*hi
 x=2*hi-4*lo*lo+term+rest+loss+hi*hi
 Z=max(up_root(Q(32,a),1,2,16384),hi+up_root(x,1,2,16384)+Q(1,16384))
 assert Z*Z-2*Z*hi>2*hi-4*lo*lo+term+rest+loss
 assert Z*Z*a>=32
 return Z
bands=[]
for j in range(nb):
 lo=R*j/nb;hi=R*(j+1)/nb;Z=root_bound(hi,lo)
 bands.append((lo,hi,Z,Z/(1-2*hi)))
M0=2+2*max(z for _,_,z,_ in bands)+B(R)
Xmax=max(x for *_,x in bands)
assert Xmax<Q(3,5)
print("adaptive Z",max(z for _,_,z,_ in bands),"Xmax",Xmax,flush=True)
worst=Q(0); wc=None
def mx(A,B,t):
 t=t if not B else min(t,A/(2*B))
 return A*t-B*t*t
for i in range((Xmax*m).__ceil__()):
 x=Q(i,m);X=min(Xmax,Q(i+1,m));base=X*X*(1-X)
 flux=up_root(X,2,3,m)/7
 ends=[]
 for lo,hi,M,extra in ((Q(0),Q(1,32),M0+2,0),(Q(1,32),R,M0,Q(1,a))):
  elig=[max(lo,l) for l,h,z,y in bands if x<=y and max(lo,l)<=min(hi,h)]
  if elig:
   for q in (min(elig),hi):
    u=1-2*q
    ends.append((u**3,u*u,M*q*q+extra+Q(19,10*a)*u*u+Q(2,a*a)+Q(2,a**3)))
 if not ends: continue
 for j in range(((1-x)*m).__ceil__()):
  w=Q(j,m);W=min(1-x,Q(j+1,m));A=1-2*x-w*w;B1=max(Q(0),1-X-W)
  V=min(X,W);F=flux*(X*X+Q(121,288)*W*W);C=X*X
  T=min(V,2*F/C)
  n0=mx(max(Q(0),A+C),B1,T)
  n1=(V if A>=0 else T) if not B1 else max(T,min(V,A/(2*B1)))
  val=max(n0,A*n1-B1*n1*n1+2*F) if T<V else n0
  c=(base+val)/2
  q=max(c*a1+e for a1,_,e in ends)
  if q>worst:worst=q;wc=(i,j)
print("low",worst,wc,flush=True)

assert worst<Q(369,5000)
assert 15*a>2*r*a+4
clean=c0*a**3-a-3
for x in (Q(5,72)*a**3+2*a+2,Q(369,5000)*a**3,
          Q(281,4000)*a**3+Q(7,8)*a*a+4*a+3,
          (c0-eps)*a**3+3*a*a): assert Q(clean-x,a*a)>Q(1,32)
assert Q(a*a,32)>a+2
print("tail",a,"PASS")
