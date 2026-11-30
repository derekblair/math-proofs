from itertools import *
Ms=[[(0,1),(2,3),(4,5)],[(0,1),(0,2),(3,4)],[(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)],[(0,1),(0,2),(1,2)]]
for i,M in enumerate(Ms):
 E=[e for e in combinations(range(6),2) if e not in M]
 def pair(p,e):return tuple(sorted((p[e[0]],p[e[1]])))
 Ps=[tuple(E.index(pair(p,e)) for e in E) for p in permutations(range(6)) if set(pair(p,e) for e in M)==set(M)]
 def action(g,p):
  a,b,k=g;j,l=p[a],p[b]
  return (j,l,k) if k else (min(j,l),max(j,l),0)
 G=[r for a,b in combinations(range(12),2) for r in ((a,b,0),(a,b,1),(b,a,1))]
 C={min(tuple(sorted((action(a,p),action(b,p)))) for p in Ps) for a,b in combinations(G,2) if len(set(a[:2]+b[:2]))==4}
 with open(f'P{i}.in','w') as f:
  for a,b in sorted(C):print(*a,-1,0,0,*b,-1,0,0,file=f)
 print(i,len(Ps),len(C))
