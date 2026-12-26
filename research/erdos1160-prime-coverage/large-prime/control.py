from math import comb, prod
from functools import cache
g=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289]
@cache
def gl(d):return prod((1<<d)-(1<<i) for i in range(d))
@cache
def G(a):
 if a<=10:return g[a]
 return 1+sum(3*(d//2+1)*2**((a-d-1)*d*(d+1)//2+d*comb(a-d-1,2)) for d in range(1,a))
@cache
def clean(n):
 if n<=10:return g[n]
 best=0
 for d in range(1,n):
  l=n-d;N=d*(d+1)//2
  good=2**(l*N)-(2**l-1)*2**((l-1)*N)-(2**d-1)*(1+(2**l-1)*(2**(d-1)-1))*2**(l*(N-d+1))
  best=max(best,good//(gl(d)*gl(l)))
 return best
@cache
def cap(a,e):
 S=0
 for j in range(a+1):
  k=a-j
  for m in range(e,k+1,e):
   r=m//e;c=k-m
   for s in range(c+1):
    x=c-s
    for T in range(1,r+1):
     Y=r-T
     E2=x*e*T*T + e*Y*(2*s*T+e*T*T+T) + e*comb(Y,2)*(2*s+2*e*T+e-1) + (2*e*T+e)*x*Y
     A=2**((s*x*c+E2+1)//2)
     B=G(c)*2**(x*(2*c-x)+(E2+1)//2)
     sign=1 if j==0 else min(2**(k*(s+T)+c),gl(s)*2**(e*T*T+c+s*x+T*(x+e*Y)))
     S+=min(A,B)*comb(x+Y,x)*2**m*sign
 return S
bad=[];special=[];checked=0
for a in range(38):
 h0=max(4,(a+3)//4)
 for h in range(h0,max(h0,a+1)+1):
  checked+=1
  m=max((cap(a,e) for e in range(max(h,10 if h==4 else h),a+1)),default=0)
  D=G(a)*2**a+m
  C=clean(a+h)
  if D>=C:
   assert (a,h) in ((15,4),(16,4))
   assert m<C and a+h>10
   special.append((a,h,m.bit_length(),C.bit_length()))
assert special==[(15,4,52,357),(16,4,68,423)]
print("uniform large-cofactor finite PASS",checked,special)
from fractions import Fraction as F
A=38
R=(F(125,864)-F(1,8))*A-F(25,36)-F(5,4*A)-F(2,A*A)
M=(F(125,864)-F(27,512))*A-F(25,36)-F(5,4)-F(128,243)-F(4,A)-F(2,A*A)
assert R>0 and M>0
assert 2**A> (A+1)**4
assert 2**10==1024 and all((pow(2,e,q)!=1) for q in (11,13) for e in range(1,10))
print("uniform large-cofactor analytic PASS",R,M)

