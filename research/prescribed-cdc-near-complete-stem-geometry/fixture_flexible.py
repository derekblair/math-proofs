from collections import Counter
from itertools import combinations, product
from audit_flexible import compute,D
G=tuple(combinations(range(6),2))[1:]
s=(0,8,13)
cap,plan=compute(s)
assert cap<D
W=dict(zip(s,plan))
T=(0,1)
for j in range(2,14):T=(T,j)
def colours(T,c):
 if isinstance(T,int):
  yield {T:c};return
 for q in range(1,4):
  if q==c:continue
  for a,b in product(colours(T[0],q),colours(T[1],c^q)):yield a|b
def rank(c):
 B={}
 for j,(i,k) in enumerate(G):
  q=c[j];x=(q<<(2*i))^(q<<(2*k))
  while x:
   t=x.bit_length()
   if t not in B:B[t]=x;break
   x^=B[t]
 return len(B)
N=Counter()
for h in (1,2,3):
 for x in colours(T,h):
  # Every quantified virtual tree coloring extends to its actual hardcoded
  # desired hue through two real unary internal vertices with mono offshoots.
  for q,t in W.items():
   a=x[q]
   z=next(c for c in (1,2,3) if c not in (a,t))
   assert all({c,d,c^d}=={1,2,3} for c,d in ((a,z),(z,t)))
  N[rank(x|W)]+=1
assert N[10]>0 and sum(v*((1<<(10-k))-1) for k,v in N.items())*D <= cap*sum(N.values())
print('three actually flexible physical stubs, fixed hues',W,'rank histogram',sorted(N.items()))
