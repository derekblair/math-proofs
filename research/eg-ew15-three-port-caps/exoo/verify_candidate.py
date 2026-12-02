from itertools import combinations,permutations
from collections import defaultdict
from pathlib import Path
lines=Path('CANDIDATE.txt').read_text().splitlines()
_,nv,_,root=lines[0].split()
nv=int(nv);root=int(root);F=[tuple(map(int,l.split())) for l in lines[1:]]
assert len(set(map(frozenset,F)))==len(F)
V={x for t in F for x in t}
E=defaultdict(list)
for i,t in enumerate(F):
 assert len(set(t))==3
 for x,y in combinations(t,2):E[tuple(sorted((x,y)))].append(i)
assert all(len(x)==2 for x in E.values())
assert len(V)==nv and V==set(range(nv)) and len(V)-len(E)+len(F)==2
def graph(edges,vs=()):
 g={v:set() for v in vs}
 for x,y in edges:g.setdefault(x,set()).add(y);g.setdefault(y,set()).add(x)
 return g
def reached(g,start):
 W={start};todo=[start]
 while todo:
  Q=g[todo.pop()]-W;todo+=list(Q);W|=Q
 return W
primal_edges=list(E.values());G=graph(primal_edges)
assert len(reached(G,0))==len(F)
for v in V:
 R=graph([tuple(x for x in f if x!=v) for f in F if v in f])
 assert all(len(n)==2 for n in R.values())
 assert len(reached(R,next(iter(R))))==len(R)
# Closed connected 2-manifold with Euler characteristic 2 is a sphere.
assert all(len(n)==3 for n in G.values())
H=graph([e for e in primal_edges if root not in e])
def find(g,D=(4,8,16,32)):
 def go(start,P):
  j=len(P)
  if j in D and start in g[P[-1]]:return P
  if j==max(D):return
  for y in sorted(g[P[-1]]):
   if y>start and y not in P:
    if r:=go(start,P+[y]):return r
 return next((a for s in sorted(g) if (a:=go(s,[s]))),None)
assert find(H) is None
assert len(H)==15 and len(reached(H,0))==15
assert {v for v in H if len(H[v])==2}==G[root]
print('explicit triangulated sphere; 16 cubic cap vertices; 15 interior; no C4/C8/C16/C32 in H')
for mode in (0,1):
 K=23-mode
 known=[(x,(x+1)%15) for x in range(15)]+[(1,15),(15,16),(16,17),(17,3)]
 p=[0,*range(18,K),4+mode]
 known+=list(zip(p,p[1:]))
 for W in permutations(sorted(G[root])):
  g=graph(known+[(K+x,K+y) for x,y in primal_edges if root not in (x,y)]+[(15+i,K+w) for i,w in enumerate(W)])
  cyc=find(g);assert cyc
  print(mode,W,'cycle',len(cyc),cyc)
