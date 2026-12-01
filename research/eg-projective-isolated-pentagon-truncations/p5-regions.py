from itertools import product,combinations
from collections import Counter
import json
e=lambda a,b:tuple(sorted((a,b)))
n=5;V=tuple(range(1,n+1));H=tuple(range(n+1))
edgecyc={e(i,(i%n)+1) for i in V};chords=sorted({e(i,j)for i,j in combinations(V,2)}-edgecyc)
star=tuple((0,i,(i%n)+1) for i in V)
se=lambda q:[e(a,b) for a,b in zip(q,q[1:]+q[:1])]
def norm(t):
 return min(q[i:]+q[:i] for i in range(len(t)) for q in (t,t[::-1]))
def connected(L):
 if not L:return False
 S={next(iter(L))[0]}
 while True:
  T=S|{t for a in L for t in a if S.intersection(a)}
  if T==S:return len(S)==len(L)
  S=T
families=[]
for k in range(2,6):
 count=Counter()
 for J in combinations(chords,k):
  # If some four consecutive seats induce only a chain, 32 already occurs.
  if any(not any(u!=a and v!=a for u,v in J) for a in V):continue
  # In C5, pairwise incident diagonals share a vertex. Hence there is a crossing pair.
  assert any(not set(a)&set(b) for a,b in combinations(J,2))
  cap=Counter({c:1 for c in edgecyc});cap.update({c:2 for c in J})
  candidates=[]
  for l in range(3,9-k): # max face length 8-k
   for a in product(V,repeat=l):
    if a!=norm(a) or any(a[i-1]==a[(i+1)%l] for i in range(l)):continue
    d=Counter(se(a))
    if (d-cap):continue
    candidates.append((a,d))
  # Enumerate multisets of k outside walks and all link checks.
  def rec(ix,m,rem,A):
   if not m:
    if rem:return
    for v in V:
     link=[]
     for Q in star+tuple(A):
      for j,x in enumerate(Q):
       if x==v:link.append(e(Q[j-1],Q[(j+1)%len(Q)]))
     if len(link)!=len(set(link)) or not connected(set(link)):return
     if set(Counter(x for a in link for x in a).values())!={2}:return
    families.append((J,A));count[tuple(sorted(map(len,A)))]+=1
    return
   lim=sum(rem.values())-3*(m-1)
   for i in range(ix,len(candidates)):
    a,c=candidates[i]
    if len(a)>lim or c-rem:continue
    rec(i,m-1,rem-c,A+[a])
  rec(0,k,cap,[])
 print('P5 outside k',k,count)
assert len(families)==26
assert json.loads(json.dumps(families))==json.load(open('p5-regions.json'))
