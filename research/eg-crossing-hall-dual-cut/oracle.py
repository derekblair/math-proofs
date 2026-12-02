"""Independent crossing/mono audit; enumerate typed-port possibilities."""
from collections import Counter
from functools import lru_cache
from itertools import product
from model import faces,cutadj,monoadj,cutfamilies,monofamilies

# Symbols 0=U,1=M,2=S-short,3=S-long.  Conditions on interior
# order are irrelevant to a single designated edge.
port=lambda a:min(a,2)
@lru_cache(None)
def endpoint_options(state):
 d,u,m,s,k=state
 counts=(u,m,s-k,k)
 return [(a,b) for a,b in product(range(4),repeat=2)
         if all(int(a==i)+int(b==i)<=counts[i] for i in range(4))]
@lru_cache(None)
def oracle(A,B):
 mono=set();cross=set()
 for a,b in endpoint_options(A):
  for c,d in endpoint_options(B):
   p,q=port(a),port(b)
   if p!=port(c) or q!=port(d):continue
   if (a==c==3) or (b==d==3):continue
   # Build the boundary palette by removing both versions of the
   # shared tips, then inserting their actual third-corner label.
   x=Counter()
   for state in (A,B):
    _,u,m,s,k=state
    x.update({0:u,1:m,2:s-k,3:k})
   for h in (a,b,c,d):x[h]-=1
   for y,z in ((a,c),(b,d)):
    x[3 if y==z==2 else port(y)]+=1
   low=sum(x[h]*v for h,v in enumerate((1,2,3,4)))
   high=sum(x[h]*v for h,v in enumerate((1,3,7,7)))
   if any(low<=t<=high for t in (4,8,16,32)):continue
   if p==q:mono.add(p)
   else:cross.update((p,q))
 return mono,cross

F=faces(8);cuts=0
for A in F:
 for B in F:
  m,c=oracle(A,B)
  assert m=={i for i in range(3) if monoadj(A,B,i)}
  assert c=={i for i in range(3) if cutadj(A,B,i)}
  cuts+=1
print('direct ordered port adjacency audit',cuts,'pairs')
for i in range(3):
 for family in cutfamilies(F,i):
  assert all(i not in oracle(A,B)[1] for A in family for B in family)
 for family in monofamilies(F,i):
  assert all(i not in oracle(A,B)[0] for A in family for B in family)

words=0
for d in range(3,9):
 for w in product(range(3),repeat=d):
  for i in range(3):
   k=w.count(i)
   m=sum(w[j]==w[j-1]==i for j in range(d))
   c=sum((w[j]==i)!=(w[j-1]==i) for j in range(d))
   assert 2*k-d<=m<=k-int(0<k<d)
   assert 2*int(0<k<d)<=c<=2*min(k,d-k)
  words+=1
assert any(oracle(a,b)[1]=={0,1} for a in F for b in F)
assert any(oracle(a,b)[1]=={0,2} for a in F for b in F)
# Long-tail example: saturated U capacity, so replacing 2U with U
# (or suppressing U incidence altogether) is not sound.
tail=(0,1)*6+(0,1)
assert len(tail)==14
assert sum(tail[j]!=tail[j-1] for j in range(len(tail)))==2*tail.count(0)
print('cyclic boundary counts audit',words,'words; long-tail saturation and both cut endpoint choices checked')
