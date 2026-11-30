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
 H=set()
 with open(f'CAP{i}.in','w') as f:
  for l in open(f'RESULT{i}.log'):
   if not l.startswith('HARD '):continue
   r=tuple(map(int,l.split()[1:13]));a=r[:6];b=r[6:];X=sorted(set(range(10))-set(a[:2]+b[:2]))
   H.update(tuple(sorted((action(a[:3],p),action(b[:3],p)))) for p in Ps)
   for x,r,s in product(X,range(2),range(2)):
    print(*a[:3],x,r,s,*b,file=f);print(*a,*b[:3],x,r,s,file=f)
 N=defaultdict(set)
 for a,b in H:N[a].add(b);N[b].add(a)
 T={can((a,b,c)) for a,b in H for c in N[a]&N[b]}
 print(i,len(H),len(T),flush=True)
 with open(f'TRI{i}.in','w') as f:
  for row in sorted(T):
   print(*(v for g in row for v in (*g,-1,0,0)),file=f)
