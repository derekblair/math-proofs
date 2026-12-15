from itertools import combinations
from collections import Counter
n=7; edge=lambda a,b:frozenset([a,b])
sq=[(z,i,j) for i,j in combinations(range(n),2) for z in range(1<<n) if not (z&(1<<i|1<<j))]
def ed(s):
 z,i,j=s; return {edge(z,z^1<<i),edge(z,z^1<<j),edge(z^1<<i,z^1<<i^1<<j),edge(z^1<<j,z^1<<i^1<<j)}
def d(C):return set(s for s in sq if len(ed(s)&C)%2)
def blocks(s):
 z,i,j=s
 for k in range(n):
  if k in (i,j):continue
  Z=z&~(1<<k); prod=[]
  for a,b in combinations(sorted([i,j,k]),2):
   l=({i,j,k}-{a,b}).pop();prod.extend([(Z,a,b),(Z^1<<l,a,b)])
  yield set(prod)
for k in range(4):
 C={edge(0,1)}
 for rr in range(3):
  u,v=1<<(2*rr+1),1<<(2*rr+2); c=0 if rr<k else u^v
  C.update([edge(u,c),edge(v,c)])
 D=d(C)
 ok=[s for s in sq if s not in D and all(len(H&D)>=2 for H in blocks(s))]
 assert len(D)==[36,32,20,0][k]
 assert len(ok)==[3,6,1,0][k]
 print(k,len(D),len(ok),ok)
def ball(z):return {z}|{z^(1<<i) for i in range(7)}
def verts(s):
 z,i,j=s;return {z,z^(1<<i),z^(1<<j),z^(1<<i)^(1<<j)}
allH={tuple(sorted(H)) for s in sq for H in blocks(s)}
def linear(rows,n):
 piv={}
 for m,rhs in rows:
  while m:
   p=m.bit_length()-1
   if p in piv:
    h,b=piv[p];m^=h;rhs^=b
   else:
    piv[p]=m,rhs;break
  if not m and rhs:return None
 free=[i for i in range(n) if i not in piv]
 def extend(w):
  for p,(m,b) in sorted(piv.items()):
   if (m&w).bit_count()%2!=b: w^=1<<p
  return w
 return free,extend
k=1
C={edge(0,1),edge(2,0),edge(4,0),edge(8,24),edge(16,24),edge(32,96),edge(64,96)}
D=d(C);ds=sorted(D)
states=Counter(); distinct=set()
for s in sq:
 if s in D or not all(len(H&D)>=2 for H in blocks(s)):continue
 rows0=[(sum(1<<i for i,f in enumerate(ds) if f in H),int(s in H)) for H in allH]
 maskV=[sum(1<<i for i,f in enumerate(ds) if v in verts(f)) for v in range(128)]
 for a in range(128):
  P=ball(a)^ball(0)^verts(s)
  sol=linear(rows0+[(maskV[v],int(v in P)) for v in range(128)],len(D))
  if sol:
   free,f=sol
   assert len(free)<=16
   for t in range(1<<len(free)):
    w=f(sum(1<<i for j,i in enumerate(free) if t>>j&1));cnt=w.bit_count()+1
    states[len(free),a.bit_count(),cnt]+=1
    distinct.add((s,a,w))
print('k1 feasible support equations',len(distinct),sorted(states.items()))
assert not distinct
