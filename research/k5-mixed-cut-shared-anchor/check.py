from itertools import combinations,product
from collections import Counter
from functools import lru_cache
E=list(combinations(range(5),2));F=(1<<len(E))-1
V=[0]*(F+1)
for m in range(1,F+1):
 p=m&-m;V[m]=V[m^p]|sum(1<<v for v in E[p.bit_length()-1])
B=[m for m in range(1,F) if m&1 and 4<=m.bit_count()<=6]
H=Counter()
for i,a in enumerate(B):
 for b in B[i+1:]:
  h=max((V[a&x]&V[(F^a)&(F^x)]).bit_count() for x in (b,F^b));H[h]+=1
assert len(B)==336 and dict(sorted(H.items()))=={2:6330,3:24510,4:19245,5:6195}
print(len(B),'balanced cuts and max common-boundary histogram',dict(sorted(H.items())))
best={4:0,5:0}
for a in range(1,F):
 for j in range(a+1,F):
  if a&j:continue
  h=(V[a]&V[j]).bit_count()
  if h<4:continue
  C=[m for m in B if (m&a==a and m&j==0) or (m&j==j and m&a==0)]
  best[h]=max(best[h],len(C))
assert best=={4:50,5:14}
print('common-anchor family maxima',best)
def bd(m):return (V[m]&V[F^m]).bit_count()
@lru_cache(None)
def bw(m):
 if m&(m-1)==0:return bd(m)
 p=m&-m;b=(m-1)&m;cost=9
 while b:
  if b&p:cost=min(cost,max(bw(b),bw(m^b),bd(m)))
  b=(b-1)&m
 return cost
assert bw(F)==4
print('binary branchwidth literal subset recurrence',bw(F))
for A,C,cap in [([(0,3),(1,2)],[(0,2),(1,3)],4), ([(0,1),(2,3),(0,4)],[(0,2),(3,4),(1,4)],5)]:
 D=[range(3) if i<cap else range(1) for i in range(5)]
 opts=list(product(*D))
 for x in opts:
  a={e:(x[e[0]],x[e[1]]) for e in A}
  for y in opts:
   b={e:(y[e[0]],y[e[1]]) for e in C}
   # Independently solve each role's one-hot constraints: the witness sets
   # per role are intersected, then multiply cardinalities to count tuples.
   w=[set(d) for d in D]
   for (u,v),(s,t) in a.items():w[u].intersection_update([s]);w[v].intersection_update([t])
   for (u,v),(s,t) in b.items():w[u].intersection_update([s]);w[v].intersection_update([t])
   ans=1
   for d in w:ans*=len(d)
   assert ans==int(x==y)
 print('one-hot exact evaluation grid',len(opts)**2,'entries; width',cap)
