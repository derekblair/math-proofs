"""Independent directed-dart rotation enumeration, no contour implementation."""
from collections import Counter
from itertools import product
import json
from pathlib import Path

def directed(C):return list(zip(C,C[1:]+C[:1]))
def norm(e):return tuple(sorted(e))

J=json.loads(Path(__file__).with_name('fixture.json').read_text())
T=[tuple(e)for e in J['tree']]; S=J['prescribed']; C=J['cover']
edges=T+[e for P in S for e in directed(P)]
assert len(set(map(norm,edges)))==len(edges)

N=24; neighbors=[[]for _ in range(N)]
for a,b in edges:neighbors[a].append(b);neighbors[b].append(a)
assert all(len(row)==3 for row in neighbors)
assert set(sum(S,[]))==set(range(13)) and sum(map(len,S))==13
assert set(v for v in range(N) if sum(v in e for e in T)==1)==set(range(13))

def seen(A,u):
 s={u};q=[u]
 for v in q:
  for a,b in A:
   if v==b:a,b=b,a
   if v==a and b not in s:q.append(b);s.add(b)
 return s
assert len(T)==N-1 and len(seen(T,0))==N # tree
assert all(len(seen(edges[:i]+edges[i+1:],0))==N for i in range(len(edges)))
assert all(len(P)>=3 and len(set(P))==len(P)for P in C)
assert all(P in C for P in S)
assert Counter(norm(e)for P in C for e in directed(P))==Counter({norm(e):2 for e in edges})

darts=[(a,b)for e in edges for a,b in (e,e[::-1])]
idx={d:i for i,d in enumerate(darts)}
incoming=[[idx[a,b]for a in neighbors[b]]for b in range(N)]
outgoing=[[[idx[b,neighbors[b][(j+k)%3]]for j in range(3)]for k in (1,2)]for b in range(N)]

# Orient each prescribed face; it uniquely pins rotations at its own
# vertices. All other rotations are independently enumerated, no symmetry.
F=Counter()
for signs in product((1,-1),repeat=4):
 permanent=[None]*N
 for P,d in zip(S,signs):
  for j,b in enumerate(P):
   a,c=P[(j-d)%len(P)],P[(j+d)%len(P)]
   permanent[b]=(neighbors[b].index(c)-neighbors[b].index(a))%3-1
 assert all(z in (0,1)for z in permanent[:13])
 for mask in range(1<<11):
  successor=[None]*len(darts)
  for b in range(N):
   choice=permanent[b] if b<13 else (mask>>(b-13)&1)
   for i,j in zip(incoming[b],outgoing[b][choice]):successor[i]=j
  used=0; bad=False; count=0
  for i in range(len(darts)):
   if used>>i&1:continue
   visited=0; j=i;count+=1
   while not (used>>j&1):
    used|=1<<j
    a,b=darts[j]
    if visited>>a&1:bad=True
    visited|=1<<a
    j=successor[j]
   assert j==i
  F[bad]+=1
assert F=={True:32768},F
print('direct dart rotations: 32768 checked, 0 have all simple oriented faces containing the prescription')
print('unrestricted positive control: 10 literal simple circuits, exactly two covers on each of 36 physical edges')
