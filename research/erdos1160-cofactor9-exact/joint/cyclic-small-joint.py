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

for a in range(6,23):
 S=0
 for signed in (0,1):
  k=a-signed
  for m in range(6,k+1,2):
   c=k-m
   for v in range(1,m//6+1):
    u=(m-6*v)//2
    for s in range(c+1):
     x=c-s
     for t2 in range(u+1):
      for t6 in range(1,v+1):
       y=u-t2;z=v-t6
       V2=s*t2+t2+comb(t2,2)+3*t6*t6
       V6=s*t6+2*t6+3*comb(t6,2)+2*t2*t6
       E=x*(t2*t2+3*t6*t6)+2*y*V2+6*z*V6+2*comb(y,2)*(s+t2)+6*comb(z,2)*(s+2*t2+3*t6+1)
       E+=(12*t6+6)*y*z+x*((2*t2+1)*y+(6*t6+3)*z)
       pure=2**(s*x*c//2)
       relative=G(c)*2**(x*(2*c-x))
       si=(2**(c+s*x+(t2+t6)*(x+2*y+6*z))*fixed(s,1)*(gl(t2,4)//gl(t2,2))*(gl(t6,64)//gl(t6,8))) if signed else 1
       S+=2**E*min(pure,relative)*si*comb(x+y+z,x)*comb(y+z,y)
 n=a+4; l=(n+[3,2,1][n%3])//3;d=n-l
 L=l*d*(d+1)//2-d*d-l*l-1
 print(a,S.bit_length(),L,S<2**L)
 assert S*2**(a+3)<2**L and 2*n-1-d*l<=-2 and l-d*(d+1)//2<=-2
print('C9 faithful small 6..22 stronger joint share PASS')
