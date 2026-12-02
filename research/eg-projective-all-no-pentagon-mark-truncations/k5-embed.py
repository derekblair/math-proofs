from itertools import product, permutations
from collections import Counter
import json
N=5; V=list(range(N));E=[(i,j) for i in V for j in V if i<j]
inner=[(i,j) for i,j in E if i!=0]
rot=[[tuple((a,*p)) for p in permutations([x for x in V if x not in (i,a)])] for i in V for a in [min(x for x in V if x!=i)]]
rot[0]=rot[0][:1]
D=[(i,j) for i in V for j in V if i!=j]
di={x:i for i,x in enumerate(D)}
rev=[di[j,i] for i,j in D]; ends=[v for u,v in D]
edgeids={e:i for i,e in enumerate(inner)}
eb=[0 if min(u,v)==0 else 1<<edgeids[tuple(sorted((u,v)))] for u,v in D]
count=Counter(); out=[]
for R in product(*rot):
 n=[[di[v,R[v][(R[v].index(u)+s)%4]] for u,v in D] for s in (1,-1)]
 for x in range(1,1<<6):
  mask=[int(bool(x&a)) for a in eb]
  seen=set(); faces=[]
  for i in range(40):
   if i in seen:continue
   a=i; W=[]
   while a not in seen:
    seen.add(a)
    d,s=divmod(a,2)
    W.append(D[d][0])
    b=mask[d]^s
    seen.add(2*rev[d]+(1^b))
    a=2*n[b][d]+b
   assert a==i
   faces.append(tuple(W))
   if len(faces)>6:break
  if len(faces)!=6 or len(seen)!=40:continue
  # K5 on RP² with both forced B2 centered original triangles.
  assert sum(map(len,faces))==20
  tri={frozenset(f) for f in faces if len(f)==3}
  if not {frozenset((0,1,2)),frozenset((0,3,4))}<=tri:continue
  assert all(len(set(f))==len(f) for f in faces) # test short region structure
  # Canonical multiset of cyclic edge groupings; patch geometry depends only
  # on which corner path connects which adjacent rungs around each region.
  def norm(f):
   return min(tuple(g[i:]+g[:i]) for i in range(len(f)) for g in (list(f),list(f[::-1])))
  w=tuple(sorted(norm(f) for f in faces))
  if w in out:continue
  out.append(w);count[tuple(sorted(map(len,w)))]+=1
print('K5 cellular rotation region families',len(out), count)
saved=json.load(open('k5-faces.json'))
assert set(out)=={tuple(tuple(t) for t in fs) for fs in saved}
