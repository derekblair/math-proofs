from itertools import combinations,permutations,product
from pathlib import Path
from collections import defaultdict
PWR={4,8,16,32,64,128}
PERM=tuple(permutations(range(3)))
counts=[0,0,0]
for bits in product((0,1),repeat=9):
 A=[bits[i:i+3] for i in range(0,9,3)]
 perm=all(any(A[i][p[i]] for i in range(3)) for p in PERM)
 row=any(all(x) for x in A); col=any(all(x) for x in zip(*A))
 block=any(all(A[i][j] for i in R for j in C)
            for R in combinations(range(3),2) for C in combinations(range(3),2))
 assert perm==(row or col or block)
 if perm:
  counts[0]+=1
  counts[1]+=int(row or col)
  counts[2]+=int(block and not(row or col))
print('Hall matrix controls',512,counts)
F=[tuple(map(int,l.split())) for l in Path('EXOO-H15.txt').read_text().splitlines()[1:]]
E=defaultdict(list);V=set()
for i,f in enumerate(F):
 assert len(f)==len(set(f))==3;V.update(f)
 for e in combinations(sorted(f),2):E[e].append(i)
assert len(F)==16 and len(V)-len(E)+len(F)==2
assert len(set(map(frozenset,F)))==len(F) and set(map(len,E.values()))=={2}
def graph(V,E):
 g={v:set() for v in V}
 for a,b in E:
  assert a!=b and b not in g[a]
  g[a].add(b);g[b].add(a)
 return g
def connected(g,skip=()):
 v=next(x for x in sorted(g) if x not in skip);Q=[v];S={v}
 for x in Q:
  for y in sorted(g[x]):
   if y not in S and y not in skip:S.add(y);Q.append(y)
 return len(S)==len(g)-len(skip)
for v in V:
 L=[tuple(x for x in f if x!=v) for f in F if v in f]
 ll=graph(set(x for e in L for x in e),L)
 assert all(len(n)==2 for n in ll.values()) and connected(ll)
star=graph(range(16),list(E.values()))
assert all(len(n)==3 for n in star.values())
for n in (0,1,2):
 for D in combinations(range(16),n):assert connected(star,D)
root=15;ports=tuple(sorted(star[root]))
H=graph(range(15),[(a,b) for a,b in E.values() if root not in (a,b)])
# Independently identify the fixture as Exoo H15 via Garcia §3.
byname=('Bw','Au','Ad','Bb','Aw','Bd','Aa','Bc','Bv','z','Ab','Ac','Ba','Bu','Av')
E7=('va','ab','bw','cv','wd','ac','cu','ud','db')
named={frozenset((i+a,i+b)) for i in ('A','B') for a,b in E7}
named|={frozenset(e) for e in (('Av','Bv'),('Aw','z'),('z','Bw'))}
assert named=={frozenset((byname[a],byname[b])) for a in H for b in H[a]}
assert ports==(1,9,13)
assert {v for v in H if len(H[v])==2}==set(ports)
def cycle(g):
 def go(P):
  if len(P) in PWR and P[0] in g[P[-1]]:return tuple(P)
  for v in sorted(g[P[-1]]):
   if v>P[0] and v not in P:
    if A:=go(P+[v]):return A
 for v in sorted(g):
  if A:=go([v]):return A
assert cycle(H) is None
def allpath(g,a,b):
 R={}
 def go(P):
  if P[-1]==b:R.setdefault(len(P)-1,tuple(P));return
  for y in sorted(g[P[-1]]):
   if y not in P:go(P+[y])
 go([a]);return R
A=[]
for a,b in combinations(ports,2):
 R=allpath(H,a,b);A.append(set(R))
 p=R[14];q=p+(15,)
 assert len(set(q))==16 and all(y in star[x] for x,y in zip(q,q[1:]+q[:1]))
 print('Exoo H15',a,b,'spectrum',sorted(R),'14-edge path',p)
T={(15,16),(16,17),(15,17)}
for p in PERM:
 B=graph(range(18),[(a,b) for a in H for b in H[a] if a<b]+list(T)+[(ports[i],15+p[i]) for i in range(3)])
 assert all(len(q)==3 for q in B.values())
 for n in (0,1,2):
  for D in combinations(range(18),n):assert connected(B,D)
 assert cycle(B) is not None
 for a,b in combinations(ports,2):
  assert 14 in allpath(H,a,b)
  sockets={15+p[ports.index(a)],15+p[ports.index(b)]}
  X,Y=sorted(sockets)
  s=allpath(graph((15,16,17),T),X,Y)
  assert set(s)=={1,2}
  assert {14+l+2 for l in s}=={17,18}
print('all six triangle glues preserve some dyad but none close any fixed 14-edge port route to a dyad')
def compatible(A,B):return tuple(tuple(int(any(a+b+2 in PWR for a in S for b in T)) for T in B) for S in A)
assert compatible(A,A)==compatible(A,({1,2},)*3)==((1,1,1),)*3
print('H15 self and triangle port matrices are all-compatible; star and triangle witnesses need not use the same route')
