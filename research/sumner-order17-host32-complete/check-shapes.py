from math import comb
from pathlib import Path
counts={2:1,3:21,4:264,5:1496,6:4804,7:9318,8:11848,9:10292,10:6399,11:2896,12:984,13:249,14:49,15:7,16:1}
def rooted(n,R):
 f=[1]+[0]*(n-1)
 for d in range(1,n):
  g=[0]*n
  for i,z in enumerate(f):
   if z:
    for k in range((n-1-i)//d+1):g[i+k*d]+=z*comb(R[d]+k-1,k)
  f=g
 return f[-1]
R=[0,1]
for n in range(2,18):R.append(rooted(n,R))
# Odd tree: invariant unique centroid. Each noncentroid vertex-rooting
# corresponds to marking the edge toward the centroid, and conversely to
# its farther endpoint. Marked edge halves always have unequal sizes.
u=R[17]-sum(R[i]*R[17-i] for i in range(1,9))
assert u==48629
A=set()
for l,c in counts.items():
 q=Path('SK'+str(l)+'.txt').read_text().splitlines()
 assert len(q)==c
 for row in q:
  Z=list(map(int,row.split()));assert len(Z)==32
  edges={tuple(sorted((Z[i],Z[i+1]))) for i in range(0,32,2)}
  assert len(edges)==16 and all(0<=x<y<17 for x,y in edges)
  G=[[] for _ in range(17)]
  for x,y in edges:G[x].append(y);G[y].append(x)
  V={0};Q=[0]
  for x in Q:
   for y in G[x]:
    if y not in V:V.add(y);Q.append(y)
  assert len(V)==17 and sum(len(x)==1 for x in G)==l
  def word(v,p):return '('+''.join(sorted(word(w,v) for w in G[v] if w!=p))+')'
  w=min(word(v,-1) for v in range(17))
  assert w not in A
  A.add(w)
assert len(A)==u
print('ORDER17-ALL-LEAF-STRATA-EXHAUST-AHU-PASS',u,R[17],sum(counts.values()))
