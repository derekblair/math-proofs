from itertools import product
from pathlib import Path
import json
import json
from collections import deque
E=sorted({tuple(sorted((i,(i+1)%5)))for i in range(5)}|{tuple(sorted((i+5,(i+2)%5+5)))for i in range(5)}|{(i,i+5)for i in range(5)})
T={(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,9)}
adj=[set()for _ in range(10)];Tadj=[set()for _ in range(10)]
for a,b in E:adj[a].add(b);adj[b].add(a)
for a,b in T:Tadj[a].add(b);Tadj[b].add(a)
def autos(P=(),left=frozenset(range(10))):
 if not left:
  yield P;return
 i=len(P)
 for k in sorted(left):
  if all((j in adj[i])==(P[j]in adj[k]) for j in range(i)):
   yield from autos(P+(k,),left-{k})
A=list(autos());assert len(A)==120
chords=[e for e in E if e not in T]
def trans(v,p):
 h={}
 for (a,b),c in zip(chords,v):
  h[p[a],p[b]]=c;h[p[b],p[a]]=-c
 V={0:0};todo=deque([0])
 while todo:
  a=todo.popleft()
  for b in Tadj[a]:
   if b not in V:V[b]=V[a]+h.get((a,b),0);todo.append(b)
 return tuple((V[a]+h.get((a,b),0)-V[b])%3 for a,b in chords)
P=set(product(range(3),repeat=6));P.discard((0,)*6);R=[]
while P:
 w=min(P);O={tuple((e*z)%3 for z in trans(w,p))for e in (1,-1)for p in A}
 R.append(w);P-=O
AUT=A[:]
C=json.loads(Path(__file__).with_name('embeddings.json').read_text())
assert len(C)==10 and len(set(tuple(v)for v,_ in C))==10
for lab,(A,B,P,Q) in C:
 assert tuple(lab) in R
 lab=dict(zip(chords,lab))
 E1={frozenset((3*a+s,3*b+(s+lab.get((a,b),0))%3))for a,b in E for s in range(3)}
 assert len(A)==len(B)==8 and len(set(A+B))==16
 assert len(P)>=2 and len(Q)>=2 and len(P)+len(Q)-2==8
 assert len(set(P+Q))==len(P+Q)
 assert P[0] in A and Q[0] in A and P[-1] in B and Q[-1] in B
 assert (A.index(P[0])-A.index(Q[0]))%8==4
 assert (B.index(P[-1])-B.index(Q[-1]))%8==4
 assert not (set(P[1:-1]+Q[1:-1])&set(A+B))
 for W in (A+A[:1],B+B[:1],P,Q):
  assert all(frozenset(z)in E1 for z in zip(W,W[1:]))
 print('representative',R.index(tuple(lab.get(e,0)for e in chords)),
       'verified doubled square, connector split',len(P)-1,len(Q)-1)

# Three unhandled first-cover classes, regarded as projective directions.
def normalize(v):
 q=next(x for x in v if x)
 return tuple(q*x%3 for x in v)
g={tuple(v)for v,_ in C}
bad={normalize(trans(v,p))for v in R if v not in g for p in AUT}
assert len(bad)==32
from itertools import combinations
for a,b in combinations(sorted(bad),2):
 u=normalize(tuple((x+y)%3 for x,y in zip(a,b)))
 v=normalize(tuple((x-y)%3 for x,y in zip(a,b)))
 assert u not in bad or v not in bad
print('The 32 exceptional directions contain no projective line.')
