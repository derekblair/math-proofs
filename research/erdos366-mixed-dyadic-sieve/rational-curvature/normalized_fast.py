from fractions import Fraction as F
from math import isqrt, ceil, floor
from sympy import Symbol, Poly
from random import Random
x=Symbol('x')
def iroot(n,k):
 lo,hi=0,1
 while hi**k<=n: hi*=2
 while hi-lo>1:
  m=(hi+lo)//2
  if m**k<=n: lo=m
  else: hi=m
 return lo
def det(v,w):return v[0]*w[1]-v[1]*w[0]
def gauss(H,b):
 def dot(v,w):return F(v[0]*w[0],H*H)+H*H*(v[1]-b*v[0])*(w[1]-b*w[0])
 v,w=(1,0),(0,1)
 while True:
  if dot(w,w)<dot(v,v): v,w=w,v
  q=round(dot(v,w)/dot(v,v))
  if not q:return v,w
  w=(w[0]-q*v[0],w[1]-q*v[1])

def row(C,M,L,e,stats):
 ans=set()
 a=iroot(M//C,e)
 if C*a**e<M:a+=1
 roots=[r for r in range(C) if (r*r+M)%C==0]  # tiny fixture moduli; theorem uses local roots+CRT
 def test(u):
  f=C*u**e-M
  if f>0 and isqrt(f)**2==f:ans.add((u,isqrt(f)))
 if a>L or not roots:return ans
 test(a)
 V=1
 while a+V<=L:
  U=a+2*V
  H=max(1,iroot(C*V**3//U**(e-1),6))
  for u0 in range(a+V,min(a+2*V,L+1),H):
   if H==1:
    test(u0)
    continue
   hi=min(u0+H-1,a+2*V-1,L)
   Q=1000*C*u0**(e-1)*H*H
   f=F(isqrt((C*u0**e-M)*Q**2),Q)
   b=F(e*u0**(e-1),2)/f
   g1,g2=gauss(H,b)
   sign=det(g1,g2)
   for residue in roots:
    r=(f-residue)/C
    ends=[sign*det(g1,(u,r+b*(u-u0)+F(j*10,H))) for u in (u0,hi) for j in (-1,1)]
    assert floor(max(ends))-ceil(min(ends))+1<=42
    stats[0]+=1
    for n in range(ceil(min(ends)),floor(max(ends))+1):
     if g1[0]==0:
      candidates=[g2[0]*n]
     else:
      v=[F(i-g2[0]*n,g1[0]) for i in (u0,hi)]
      candidates=[g1[0]*m+g2[0]*n for m in range(ceil(min(v)),floor(max(v))+1)]
     for uu in candidates:
      if not u0<=uu<=hi:continue
      k=((tt:=isqrt(C*uu**e-M))-residue)
      if k%C==0 and sign*det(g1,(uu,k//C))==n and tt*tt==C*uu**e-M:
       ans.add((uu,tt))
    for uu in range(u0,hi+1):
     center=C*(r+b*(uu-u0))+residue
     low=max(0,center-F(C*10,H));high=center+F(C*10,H)
     assert low*low<=C*uu**e-M<=high*high
  V*=2
 return ans
def oracle(C,M,L,e):
 return {(u,isqrt(f)) for u in range(1,L+1) if (f:=C*u**e-M)>0 and isqrt(f)**2==f}
rng=Random(33)
cases=[]
for e in (3,4):
 cases += [(C,M,rng.randint(8,90),e) for C in range(1,15) for M in range(1,35)]
 cases += [(C,C*u**e-t*t,u+30,e) for C in (1,2,7,55,121) for u in (4,78,120,440,1373) for t in (1,2,3,4) if C*u**e>t*t]
stats=[0]
for case in cases: assert row(*case,stats)==oracle(*case),case
print(len(cases),'exact normalized row controls;',stats[0],'Gauss blocks')
