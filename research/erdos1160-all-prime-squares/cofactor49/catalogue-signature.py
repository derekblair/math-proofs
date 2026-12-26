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

def mul(a,b):
 i,j=divmod(a,2);p,q=divmod(b,2)
 return 2*((i+(7 if j else 1)*p)%16)+(j^q)
def closure(S):
 S=set(S)
 while True:
  U=S|{mul(a,b) for a in S for b in S}
  if S==U:return frozenset(S)
  S=U
subs=[frozenset({0})]
for S in subs:
 for x in range(32):
  T=closure([*S,x])
  if T not in subs:subs.append(T)
from collections import Counter
print(len(subs),Counter(map(len,subs)))
assert len(subs)==28
h=[2,5,12,44,172,928]
assert all(v<g[min(a+6,10)] for a,v in enumerate(h))
print("49 catalogue a0..5 PASS")
