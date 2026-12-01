from itertools import combinations,permutations
from windows import paths,match,pairs
from collections import defaultdict
M=(*match,((0,2),(1,3)))
def graph(V,E):
 g={v:set() for v in V}
 for a,b in E:
  assert a!=b and b not in g[a]
  g[a].add(b);g[b].add(a)
 return g
def ed(e):return frozenset(e)
def direct(g,cut):
 R=defaultdict(set)
 def visit(P):
  if len(P)>=3 and P[0] in g[P[-1]]:
   W=P+P[:1]
   n=sum(ed(e) in cut for e in zip(W,W[1:]));assert n in (0,2,4)
   R[n].add(len(P))
  for y in sorted(g[P[-1]]):
   if y>P[0] and y not in P:visit(P+(y,))
 for x in sorted(g):visit((x,))
 return dict(R)
def spectrum(g,h,e):
 A={p:paths(g,h[p[0]],h[p[1]]) for p in pairs}
 B={p:paths(e[0],e[1][p[0]],e[1][p[1]]) for p in pairs}
 pack=lambda Q,m:{len(x)+len(y)-2 for x in Q[m[0]] for y in Q[m[1]] if set(x).isdisjoint(y)}
 return {2:{len(a)+len(b) for p in pairs for a in A[p] for b in B[p]},
         4:{a+b+4 for q in M for r in M if q!=r for a in pack(A,q) for b in pack(B,r)}}
def cmp(H,K,h,e):
 E=[(x,y) for g in (H,K) for x in g for y in g[x] if x<y]
 E+=list(zip(h,e));G=graph(set(H)|set(K),E)
 R=direct(G,{ed(t) for t in zip(h,e)})
 S=spectrum(H,h,(K,e))
 assert all(S[i]==R.get(i,set()) for i in (2,4))
 return S,G
def conn(g,D):
 x=min(set(g)-set(D));Q=[x];V={x}
 for u in Q:
  for w in sorted(g[u]-V-set(D)):V.add(w);Q.append(w)
 return len(V)==len(g)-len(D)
def three(g):return len(g)>=4 and all(conn(g,S) for i in range(3) for S in combinations(sorted(g),i))
H=graph(range(4),[(0,1),(1,2),(2,3),(0,3)])
K=graph((4,5),[(4,5)])
S,G=cmp(H,K,(0,1,2,3),(4,4,5,5))
assert three(G) and S=={2:{3,4,5,6},4:{6}}
print('coincident exterior end fixture',[(i,sorted(s)) for i,s in sorted(S.items())], '3-connected')
K=graph(range(4,8),[(4,5),(5,6),(6,7),(4,7)])
for e in permutations(range(4,8)):cmp(H,K,(0,1,2,3),e)
print('distinct-end four-cycle sewings',24,'complete crossing spectra agree')
H=graph(range(8),[(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,4),(7,0),(7,1),(7,4)])
K=graph((8,9),[(8,9)])
_,U=cmp(H,K,(2,3,5,6),(8,8,9,9))
_,V=cmp(H,K,(2,3,5,6),(8,9,9,8))
assert not three(U) and three(V) and not conn(U,{7,8})
print('articulation fixture: aligned cap fails explicit 2-cut; alternative cap passes all <=2 deletions')
