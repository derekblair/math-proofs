from itertools import *
from missing import Ms
from rank_symmetry import tag_maps
for i,M in enumerate(Ms):
 if i not in (7,):continue
 E=[e for e in combinations(range(6),2) if e not in M]
 Ps=tag_maps(E)
 def action(g,p):
  a,b,k=g;j,l=p[a],p[b]
  return (j,l,k) if k else (min(j,l),max(j,l),0)
 G=[r for a,b in combinations(range(10),2) for r in ((a,b,0),(a,b,1),(b,a,1))]
 orbit_lookup={}
 def can(S):
  S=tuple(sorted(S))
  if S in orbit_lookup:return orbit_lookup[S]
  O={tuple(sorted(action(g,p) for g in S)) for p in Ps}
  c=min(O)
  for x in O:orbit_lookup[x]=c
  return c
 C={can((a,b)) for a,b in combinations(G,2) if len(set(a[:2]+b[:2]))==4}
 with open(f'P{i}.in','w') as f:
  for a,b in sorted(C):print(*a,-1,0,0,*b,-1,0,0,file=f)
 print(i,len(Ps),len(C))
