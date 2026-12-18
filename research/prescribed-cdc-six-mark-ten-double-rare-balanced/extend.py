from itertools import *
from missing import Ms
from rank_symmetry import tag_maps
from collections import defaultdict
for i,M in enumerate(Ms):
 if i not in (7,):continue
 E=[e for e in combinations(range(6),2) if e not in M]
 Ps=tag_maps(E)
 def action(g,p):
  a,b,k=g;j,l=p[a],p[b]
  return (j,l,k) if k else (min(j,l),max(j,l),0)
 orbit_lookup={}
 def can(S):
  S=tuple(sorted(S))
  if S in orbit_lookup:return orbit_lookup[S]
  O={tuple(sorted(action(g,p) for g in S)) for p in Ps}
  c=min(O)
  for x in O:orbit_lookup[x]=c
  return c
 def H(fname,k):
  for l in open(fname):
   if not l.startswith('HARD '):continue
   t=list(map(int,l.split()[1:6*k+1]))
   yield tuple(tuple(t[6*j:6*j+6]) for j in range(k))
 H2=defaultdict(lambda:[set(),set()])
 for a,b in H(f'CAPR{i}.log',2):
  x,y=a[:3],b[:3]
  if a[3]>=0:H2[x,y][0].add(a)
  else:H2[x,y][1].add(b)
 B2=sorted({(A,B) for U,V in H2.values() for A in U for B in V if A[3]!=B[3]})
 with open(f'DCAP{i}.in','w') as f:
  for a,b in B2:print(*a,*b,file=f)
 B3=set();T=set();Q=set()
 for L in H(f'TRIR{i}.log',3):
  U=tuple(a[:3] for a in L)
  T.update(tuple(sorted(action(a,p) for a in U)) for p in Ps)
  X=sorted(set(range(10))-set(a for g in U for a in g[:2]))
  for j,x,l,p in product(range(3),X,range(2),range(2)):
   V=list(L);V[j]=(*U[j],x,l,p);B3.add(tuple(V))
 with open(f'TCAP{i}.in','w') as f:
  for row in sorted(B3):print(*(a for g in row for a in g),file=f)
 for U in T:
  X=sorted(set(range(10))-set(a for g in U for a in g[:2]))
  for x,y in combinations(X,2):
   for g in ((x,y,0),(x,y,1),(y,x,1)):
    S=tuple(sorted((*U,g)))
    if all(V in T for V in combinations(S,3)):Q.add(can(S))
 with open(f'QUAD{i}.in','w') as f:
  for row in sorted(Q):print(*(a for g in row for a in (*g,-1,0,0)),file=f)
 print(i,len(B2),len(B3),len(Q),flush=True)
