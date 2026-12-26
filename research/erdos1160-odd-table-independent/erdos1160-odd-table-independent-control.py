"""Exact table-independent scalar check for the individual odd window of Erdős #1160."""
from math import prod,gcd,isqrt
from functools import cache
@cache
def f(n):
 a={}
 for p in range(2,isqrt(n)+1):
  while n%p==0:a[p]=a.get(p,0)+1;n//=p
 if n>1:a[n]=1
 return a
def gl(p,d):return prod(p**d-p**i for i in range(d))
def part(n,p):
 v=1
 while n%p==0:n//=p;v*=p
 return v
def forced(n,p,a):
 c=n//p**a
 return not any(c%d==0 for d in range(p+1,c+1,p))
@cache
def U(p,a,d):
 if not a:return 1
 if d==1:return 1
 if d==a:return 1
 if a==3 and d==2:return 3
 if a==4 and d==2:return (2*(p**5-1)+p**3-1)//(p-1)
 if a==4 and d==3:return 4
 if p==3 and a==5 and d==2:return (13+13)*121+40*364
 if p==3 and a==5 and d==3:return 2*364+1093+121
 return 3*(d//2+1)*prod((p**(d*(d+1)//2+j*d)-1)//(p-1) for j in range(1,a-d))
from itertools import product
@cache
def G(n):
 if n==1:return 1
 ff=f(n)
 if len(ff)==1:
  p,a=next(iter(ff.items()));return sum(U(p,a,d) for d in range(1,a+1))
 total=0
 for hs in product(*[[(0,0)]+[(h,d) for h in range(1,a+1) for d in range(1,h+1)] for a in ff.values()]):
  F=prod(p**h for p,(h,d) in zip(ff,hs));q=n//F
  if F==1:continue
  if any(h<a and forced(n,p,a) for (p,a),(h,d) in zip(ff.items(),hs)):continue
  auto=prod(p**(d*(h-d))*gl(p,d) for p,(h,d) in zip(ff,hs))
  if auto%q: continue
  m=sum(f(q).values())
  r=G(q)
  # Upper bounds on number of lifts extending the given Fitting subgroup.
  if gcd(F,q)==1:
   if len(f(q))==1 and m==1:
    v=auto
    while v%q==0:v//=q
    M=auto//v
   else:
    M=auto**m
    # coprime Hall actions: rank specific automorphism image, bound prime factors individually
    M=prod((gl(p,d) if gcd(gl(p,d),q)>1 else 1)**m for p,(h,d) in zip(ff,hs))
  else:
   B=auto
   if len(f(q))==1 and all(h<=2 or d in (1,h) for h,d in hs):
    B=part(auto,next(iter(f(q))))
   M=B**m*F**(m*(m+1)//2)
  total+=prod(U(p,h,d) for p,(h,d) in zip(ff,hs))*r*M
 # For a forced normal Sylow of order p² and prime-power complement.
 for p,a in ff.items():
  other=f(n//p**a)
  if a==2 and len(other)==1 and forced(n,p,a):
   q,b=next(iter(other.items()))
   total=min(total,G(q**b)*(part(p*(p-1),q)**b+part(gl(p,2),q)**b))
 # For a forced normal prime Sylow, directly count actions of the complement.
 for q,b in ff.items():
  if b!=1 or not forced(n,q,b): continue
  C=q-1; v=1
  for p,a in f(n//q).items():v*=part(C,p)**a
  if len(f(n//q))==1:
   p,a=next(iter(f(n//q).items()))
   if a==2 and part(q-1,p)==p:
    total=min(total,4);continue
  total=min(total,G(n//q)*v)
 # For 3^a*q where q occurs once and 3 exactly divides q-1,
 # resolve via the 3-core rather than generic presentations.
 if len(ff)==2 and 3 in ff:
  a=ff[3];q=next(p for p in ff if p!=3)
  if ff[q]==1 and part(q-1,3)==3:
   A=G(3**a); B=G(3**(a-1)); M=3**(a-1)*q
   C=A*part(gl(3,a),q)
   D=B*part(gl(3,a-1),q)*3**((a-1)*a)*(q-1)*M
   total=min(total,C+D)
 return total
P=[1]+[0]*6
for j in range(1,7):
 for m in range(j,7):
  P[m]+=P[m-j]
assert P==[1,1,2,3,5,7,11]
maxima={}
for n in range(3,8193,2):
 m=n.bit_length();z=(-3,-2,-1)[m%3];d=(m-z)//3;k=m-d
 N=k*(k+1)//2
 A=prod(2**N-2**i for i in range(d))
 D=gl(2,k)*gl(2,d)
 L=(A+D-1)//D if m>=7 else P[m]
 v=G(n)
 assert v<L,(n,m,v,L,f(n))
 maxima[m]=max(maxima.get(m,(0,0,0)),(v,n,L))
assert set(maxima)==set(range(2,14))
assert all(maxima[m][2]<maxima[m+1][2] for m in range(2,13))
assert G(243)==19659
for m in range(2,14):
 print(m,*maxima[m])
print("ODD-INDIVIDUAL-TABLE-INDEPENDENT-4095-PASS")
