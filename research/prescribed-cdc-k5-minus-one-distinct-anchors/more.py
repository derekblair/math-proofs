from itertools import *
from os import environ
Ms=[[(0,1)]]
anch="ANCHOR" in environ
N=11 if anch else 9
D=[(9,10),(10,9)] if anch else [()]
from collections import defaultdict
for i,M in enumerate(Ms):
 E=[e for e in combinations(range(5),2) if e not in M]
 def pair(p,e):return tuple(sorted((p[e[0]],p[e[1]])))
 Ps=[tuple(E.index(pair(p,e)) for e in E)+Q for p in permutations(range(5)) if set(pair(p,e) for e in M)==set(M) for Q in D]
 def action(g,p):
  a,b,k=g;j,l=p[a],p[b]
  return (j,l,k) if k else (min(j,l),max(j,l),0)
 def can(S):return min(tuple(sorted(action(g,p) for g in S)) for p in Ps)
 H=set()
 with open(f'CAP{i}.in','w') as f:
  for l in open(f'RESULT{i}.log'):
   if not l.startswith('HARD '):continue
   r=tuple(map(int,l.split()[1:13]));a=r[:6];b=r[6:];X=sorted(set(range(N))-set(a[:2]+b[:2]))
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
