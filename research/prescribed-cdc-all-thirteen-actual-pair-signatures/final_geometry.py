from itertools import combinations, permutations, product
E=tuple(e for e in combinations(range(6),2) if e not in {(0,1),(0,2)})
P=[tuple(E.index(tuple(sorted((p[a],p[b])))) for a,b in E)
   for p in permutations(range(6))
   if {tuple(sorted((p[a],p[b]))) for a,b in {(0,1),(0,2)}}=={(0,1),(0,2)}]
assert len(P)==12
G=[r for a,b in combinations(range(13),2) for r in ((a,b,0),(a,b,1),(b,a,1))]
def image(g,p):
 a,b,k=g;x,y=p[a],p[b]
 return (x,y,k) if k else (min(x,y),max(x,y),0)
def pair(a,b):
 return min(tuple(sorted((image(a,p),image(b,p)))) for p in P)
def row(g):return (*g,-1,0,0)
def flat(a,b):return (*a,*b)
def twos():return ((a,b) for a,b in combinations(G,2) if len(set(a[:2]+b[:2]))==4)
from sys import argv
if argv[1]=='pairs':
 L=list(twos())
 assert len(L)==19305
 with open('PAIRS.in','w') as f:
  for a,b in sorted({pair(a,b) for a,b in L}): print(*flat(row(a),row(b)),file=f)
else:
 B=[]
 for l in open('PAIR-primary.log'):
  if l.startswith('HARD '):B.append(tuple(map(int,l.split()[1:13])))
 assert len(B)==4
 bad={tuple((v[:3],v[6:9])) for v in B}
 assert all(a[2]==b[2]==0 for a,b in bad)
 L=[tuple(sorted((a,b))) for a,b in twos() if pair(a,b) in bad]
 N={g:set() for g in G}
 for a,b in L:N[a].add(b);N[b].add(a)
 assert not any(N[a]&N[b] for a,b in L)
 print('hard labelled pair placements',len(L),'hard triangles 0')
 with open('CAPS.in','w') as f:
  S=set()
  for a,b in sorted(bad):
   for x,r,p in product(sorted(set(range(13))-set(a[:2]+b[:2])),range(2),range(2)):
    S.add(flat((*a,x,r,p),row(b)));S.add(flat(row(a),(*b,x,r,p)))
  assert len(S)==288
  for s in sorted(S):print(*s,file=f)
 # Direct triple scan on all unordered T groups; no A group is in the bad graph.
 T=list(combinations(range(13),2))
 triangles=0
 for A,B,C in combinations(T,3):
  if len(set(A+B+C))!=6:continue
  groups=[(*X,0) for X in (A,B,C)]
  triangles+=all(pair(a,b) in bad for a,b in combinations(groups,2))
 assert not triangles
