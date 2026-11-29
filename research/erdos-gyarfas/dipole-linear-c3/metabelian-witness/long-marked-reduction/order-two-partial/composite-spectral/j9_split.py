from itertools import product
from collections import Counter
import runpy,sys
D=runpy.run_path(sys.argv[1]); R=D['R']; can=D['can_lattice']
# GF(9) = GF(3)[z]/(z²+1).
F=list(product(range(3),repeat=2)); Z=(0,0); I=(1,0)
def add(a,b,k=1):return ((a[0]+k*b[0])%3,(a[1]+k*b[1])%3)
def mul(a,b):return ((a[0]*b[0]-a[1]*b[1])%3,(a[0]*b[1]+a[1]*b[0])%3)
def inv(a):return next(x for x in F if mul(x,a)==I)
def pw(a,k):
 if k<0:a,k=inv(a),-k
 r=I
 for _ in range(k):r=mul(r,a)
 return r
def aug(A):
 c=tuple(sum(v for (i,j),v in A if i==i0)for i0 in (0,1))
 return c[0]-c[1],c[1]
X=sorted({(r,aug(A)) for r,W in R.items() for A in W if not any(can([aug(A)],z) for z in ((1,0),(0,1)))})
AU=[]
for bits in product((0,1),repeat=len(X)):
 U=frozenset(k for k,b in zip(X,bits) if b)
 if not any(can([a for _,a in U],z) for z in ((1,0),(0,1))):AU.append(U)
assert len(X)==8 and len(AU)==32
for la in F:
 if la[1]==0:continue
 assert next(k for k in range(1,9) if pw(la,k)==I)==(4 if la[0]==0 else 8)
 E={}
 for r,W in R.items():
  A0=add(pw(la,r),I,-1); ai=inv(A0)
  for A in W:
   C=Z
   for (i,j),k in A:
    if i==1:C=add(C,pw(la,j),k)
   c=(r,aug(A))
   E.setdefault(c,set()).add(mul(ai,C))
 m=0; C=Counter()
 for U in AU:
  Z0=set().union(*(E[x] for x in U))
  m=max(m,len(Z0));C[len(Z0)]+=1
 assert m==(7 if la[0]==0 else 6)
 print("PASS irreducible",la,"max occupied",m)
print('split (+1,−1)')
S=set(F)
stats=Counter();full=[]
for u,dminus in product(range(3),range(2)):
 for U in AU:
  if any(((s+t)*u+t)%3 for r,(s,t) in U):continue  # (a,b) coeff => a,d: a coeff s+t
  V=sorted({C for _,C in U})
  for cs in product(range(3),repeat=len(V)):
   augvals=dict(zip(V,cs))
   bad=set()
   for r,W in R.items():
    for A in W:
     C=aug(A)
     if (r,C) not in U:continue
     ym=sum(k*((-1)**(j%2)) for (i,j),k in A if i==1)%3*dminus%3
     yp=(augvals[C]+sum(k*j*(u if i==0 else 1) for (i,j),k in A))%3
     for x,y in S:
      if (((-1)**r-1)*x-ym)%3==0 and (r*y-yp)%3==0:bad.add((x,y))
   stats[u,dminus,len(bad)]+=1
   if len(bad)==9:full.append((u,dminus,U,cs))
Mmax={k:max((n for u,v,n in stats if (u,v)==k),default=-1) for k in product(range(3),range(2))}
assert Mmax=={(0,0):3,(0,1):3,(1,0):9,(1,1):7,(2,0):3,(2,1):3}
assert all(d==0 and u==1 for u,d,*rest in full)
print('PASS split (+1,-1) maximal occupied roots:',sorted(Mmax.items()))

# Independent cardinality catalogue for the two order-nine groups.
from math import gcd
vals=set()
for a in range(1,9):
 if gcd(a,9)!=1:continue
 n2=9//gcd(9,1+a); n3=9//gcd(9,1+a+a*a)
 if n3==3:assert a%3==1 and pow(a,1,3)==1
 vals.add((n2,n3))
assert vals=={(1,9),(3,9),(9,3)}
print("PASS C9 spectral pairs",sorted(vals))
pairs=set();cnt=0
for a,b,c,d in product(range(3),repeat=4):
 if (a*d-b*c)%3==0:continue
 cnt+=1
 def image(A):
  return len({((A[0]*x+A[1]*y)%3,(A[2]*x+A[3]*y)%3) for x,y in F})
 Q2=(a*a+b*c,b*(a+d),c*(a+d),d*d+b*c)
 n2=image((1+a,b,c,1+d));n3=image(tuple(u+v+w for u,v,w in zip((1,0,0,1),(a,b,c,d),Q2)))
 pairs.add((n2,n3))
 if n2==n3==3:assert (a+d)%3==0 and (a*d-b*c)%3==2
 if n2==n3==9:
  assert not any((z*z-(a+d)*z+a*d-b*c)%3==0 for z in range(3))
assert cnt==48 and pairs=={(1,9),(3,3),(3,9),(9,1),(9,9)}
print("PASS F3² spectral pairs",sorted(pairs))
P=[(0,0,0)]
exponent=0
for j in '01012012':
 s,r,x=P[-1];sg=1-2*s
 if j=='1':
  exponent+=sg;x=(x+sg*(-1)**r)%3
 if j=='2':
  assert (s,r) in ((0,0),(1,1));r^=1
 P.append((1-s,r,x))
assert P[0]==P[-1] and len(set(P[:-1]))==8 and exponent==-1
print("PASS cyclic principal projected C8 at a=-b of order three, exponent=-1")
