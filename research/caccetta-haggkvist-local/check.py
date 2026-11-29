from itertools import combinations,product
from collections import Counter
seen=Counter()
for n in range(1,6):
 pairs=list(combinations(range(n),2)); triples=list(combinations(range(n),3))
 for choices in product(range(3),repeat=len(pairs)):
  A=[[0]*n for _ in range(n)]
  for (u,v),x in zip(pairs,choices):
   if x==1:A[u][v]=1
   if x==2:A[v][u]=1
  def cycle(u,v,w):return A[u][v]*A[v][w]*A[w][u]+A[v][u]*A[u][w]*A[w][v]
  if any(cycle(*t) for t in triples):continue
  ds=[sum(row) for row in A]; bs=[sum(A[u][v] for u in range(n)) for v in range(n)]
  states=Counter(sum(A[u][v]+A[v][u] for u,v in combinations(t,2)) for t in triples)
  T=states[3]; P=states[1]
  assert 3*T==sum((a+b)**2 for a,b in zip(ds,bs))-n*sum(ds)+P
  local=[sum(A[u][w] for u in range(n) for w in range(n) if A[v][u] and A[v][w]) for v in range(n)]
  assert sum(local)==T
  if min(ds)==max(ds):
   d=ds[0]
   assert 3*T==n*d*(4*d-n)+sum((b-d)**2 for b in bs)+P
   if d>0 and 3*d>=n:assert 3*max(local)>=d*d
   seen[n,'outregular']+=1
  seen[n,'triangle-free']+=1
print(dict(seen))
