from math import comb,prod
from functools import cache
g=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289]
@cache
def gl(n,q=2): return prod(q**n-q**i for i in range(n))
@cache
def fixed(s,j):
 k=2**j
 def mults(i,left):
  if i>k:
   if left==0:yield ()
   return
  for x in range(left//i+1):
   for y in mults(i+1,left-i*x): yield (x,)+y
 result=0
 for m in mults(1,s):
  exp=sum(sum(m[i:])**2 for i in range(k))
  semi=sum(x*x for x in m)
  den=2**(exp-semi)*prod(gl(x) for x in m)
  v,r=divmod(gl(s),den);assert not r
  result+=v
 return result
def G(a):
 if a<=10:return g[a]
 total=0
 for d in range(1,a+1):
  b=max(10,d)
  N=d*(d+1)//2
  if d<=10:
   total+=g[10]*2**sum(N+d*(i-d) for i in range(b,a))
  else:
   j=a-d
   total+=(3*(d//2+1) if j else 1)*2**sum(N+d*i for i in range(1,j))
 return total
for a in [12]:
 S=0
 D={}
 for j in range(3):
  k=a-j
  for r in range(1,k//4+1):
   c=k-4*r
   assert c>=0
   for s in range(c+1):
    x=c-s
    for T in range(1,r+1):
     Y=r-T
     E=2*x*T*T + 4*Y*(s*T+(3*T*T+T)//2) + 4*(s+3*T+1)*comb(Y,2) +(4*T+2)*x*Y
     raw=2**(s*x*c//2)
     rel=G(c)*2**(x*(2*c-x))
     signed=(2**(c+s*x+T*(x+4*Y))*fixed(s,j)*(gl(T,16)//gl(T,2**(4//2**j)))) if j else 1
     v=min(raw,rel)*signed*2**E*comb(x+Y,x)
     S+=v
     D[4*r]=D.get(4*r,0)+v
 assert D=={4:2922489506899309156810753,8:189136773949249,12:4563402753}
 print('a=12 moving exact',D,{m:c.bit_length() for m,c in D.items()})