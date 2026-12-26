from functools import reduce
from operator import xor
from random import Random
from collections import Counter
R=Random(935612)
def H(z):
 z=list(z)
 for d in (1,2,4,8,16,32,64):
  for x in range(128):
   if not x&d:z[x],z[x|d]=z[x]+z[x|d],z[x]-z[x|d]
 return z
def parity(v):return v.bit_count()%2
def check(V,M,C):
 z=[0]*128
 for i,v in enumerate(V):z[v]=1-2*(M>>i&1)
 u=[i for i,s in enumerate(H(z)) if s%3]
 w=len(u);r=reduce(xor,u,0)
 # Compare to the constant obtained from circuit index zero.
 assert C&1
 a=parity(r&V[0])^((w%2)*(M&1))
 for i,x in enumerate(V):
  assert parity(r&x)^((w%2)*(M>>i&1))^a == (1-(C>>i&1))
 if w%2:
  # Odd local count implies the signs are affine on the entire nine-site side.
  assert parity(M&C)==0
 return w,r
basis=[0,1,2,4,8,16,32,64]
for x in (3,15,63):
 C=(x<<1)|1|256
 V=basis+[x]
 A=Counter(check(V,M,C)[0] for M in range(512))
 print('relation length',C.bit_count(),'centred weights',sorted(A.items()))
 for M in (0,256):print('normalized',x,M,check(V,M,C))
 for _ in range(240):
  t=R.randrange(128);B=[];span={0}
  while len(B)<7:
   e=R.randrange(128)
   if e in span:continue
   B.append(e);span|={v^e for v in span}
  W=[t^reduce(xor,(b for i,b in enumerate(B) if v>>i&1),0) for v in V]
  check(W,R.randrange(512),C)
print('1536 literal sign assignments and 720 affinely relabelled cases checked')
