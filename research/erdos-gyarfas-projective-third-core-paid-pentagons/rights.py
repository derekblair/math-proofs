from local import *
def adjacency(T,U):
 R=set()
 for a in combinations_with_replacement(sorted(set(T)),2):
  for b in product(sorted(set(U)),repeat=2):
   v,w=diff(T,a),diff(U,b)
   if v is None or w is None:continue
   x=tuple(third(y,z) for y,z in zip(a,b))
   if None not in x and ok(v+w+x):R.add((a,tuple(sorted(b))))
 return sorted(R)
T=(*P,A,B)
K={}
for i in range(2,12):
 for j in range(i,12):
  R=adjacency(T[i],T[j])
  if R:K[i,j]=R
assert K=={(2,4):[((0,0),(0,0))],
 (3,4):[((0,0),(0,0))],
 (4,4):[((0,0),(0,0)),((0,1),(0,1))],
 (2,10):[((0,1),(0,1))],(5,10):[((0,1),(0,1))]}
print('exact relaxed paid-target adjacency',K)
for j in range(2,10):
 mark=() if j not in (2,3,4) else tuple(x for x in P[j] if x in (2,3))
 if mark:assert len(mark)==1
 limit={2:7,3:7,4:7,5:8,6:7,7:6,8:7,9:7}[j]
 for a,b in combinations_with_replacement(sorted(set(P[j])),2):
  if diff(P[j],(a,b)) is None:continue
  if mark and mark[0] not in (a,b):continue
  if j==5 and (a,b)!=(1,1):continue
  for A1 in {v for w in sector(a) for v in w}:
   for B1 in {v for w in sector(b) for v in w}:
    assert not list(face_edge(P[j],a,b,A1,B1,high=limit)),(j,a,b,A1,B1)
 print('P',j,'no donor at or below',limit)
