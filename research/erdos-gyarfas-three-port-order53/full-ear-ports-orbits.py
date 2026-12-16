from itertools import combinations
from collections import deque
Q=list(range(6)); A=list(range(6,12))
B=[[12],[13,14],[15,16],[17],[18,19],[20,21]]
E={tuple(sorted(e)) for e in [*((i,(i+1)%6) for i in Q),*((i,A[i]) for i in Q),(A[0],A[3]),*((A[i],b) for i in Q for b in B[i]),*zip(B[1],B[2]),*zip(B[4],B[5])]}
plus=set(Q[::2]+A[1::2]+[b for i in Q if i%2==0 for b in B[i]])
S=[b for i in Q if i%2==0 for b in B[i]]
# These labels correspond to the L3-plus children of minus L2 vertices.
# Their number is independent of which plus L2 vertices are ports.
L={}
for b in [x for i in Q if i%2==1 for x in B[i]]:
 d=sum(b in e for e in E)
 L[b]=list(range(22+sum(map(len,L.values())),22+sum(map(len,L.values()))+3-d))
P=[x for a in L.values() for x in a]
assert len(P)==6
for a,ch in L.items():
 for c in ch:E.add(tuple(sorted((a,c))))
plus.update(P)
# Same normalization as the search engine: choose an outside prefix;
# its labels need not be exchanged with anything in P.
outside=list(range(28,38))
Aplus=P+outside
def twin(i,j):
 p=list(range(38))
 for u in (i,j):
  x,y=B[u];p[x],p[y]=y,x
 return p
def reflect():
 p=list(range(38))
 for i in Q:
  j=(-i)%6;p[i]=j;p[A[i]]=A[j]
  for u,v in zip(B[i],B[j]):p[u]=v
 return p
def lift(p):
 for b in L:
  for u,v in zip(L[b],L[p[b]]):p[u]=v
 return p
gen=list(map(lift,[twin(1,2),twin(4,5),reflect()]))
q=list(range(38));i,j=L[17];q[i],q[j]=j,i;gen.append(q)
for p in gen:
 assert sorted(p)==list(range(38))
 assert {p[i] for i in plus}==plus
 assert {tuple(sorted((p[i],p[j]))) for i,j in E}==E
for t in range(4):
 marks=[(u,v) for u in combinations(S,t) for v in combinations(Aplus,3-t)
        if [x for x in v if x in outside]==outside[:sum(x in outside for x in v)]]
 loc={s:i for i,s in enumerate(marks)}
 orbits=[];seen=set()
 for root in marks:
  if root in seen:continue
  todo=deque([root]);orbit={root}
  while todo:
   u,v=todo.popleft()
   for p in gen:
    w=(tuple(sorted(p[x] for x in u)),tuple(sorted(p[x] for x in v)))
    if w not in orbit:orbit.add(w);todo.append(w)
  orbits.append(sorted(loc[x] for x in orbit));seen.update(orbit)
 assert len(marks)==[42,110,70,10][t]
 if t==3:assert orbits==[[0,5],[1,2,3,4],[6,7,8,9]]
 print(t,len(marks),len(orbits),*(a[0] for a in orbits))
