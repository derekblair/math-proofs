"""Independent Burnside check for all n5 mixed forced zero-pattern orbits."""
from itertools import combinations, permutations
from collections import Counter
from math import factorial,prod

E=tuple(e for e in combinations(range(6),2)if e[0]//2!=e[1]//2)
V=tuple(combinations(range(4),2))
def perms_on_edges(P,points):
 return tuple(points.index(tuple(sorted(P[x]for x in e)))for e in points)

W={perms_on_edges(p,E)for p in permutations(range(6))
 if all(p[2*k]//2==p[2*k+1]//2 for k in range(3))}
G={perms_on_edges(p,V)for p in permutations(range(4))}
assert len(W)==48 and len(G)==24

def pairings(z):
 if not z:yield ();return
 i,*r=z
 for j in r:
  if set(E[i]).isdisjoint(E[j]):
   for Q in pairings(tuple(x for x in r if x!=j)):yield ((i,j),)+Q

def move(q,p):
 return tuple(sorted(tuple(sorted((p[a],p[b])))for a,b in q))

def cycle(p):
 U=set(range(len(p)));A=Counter()
 while U:
  x=min(U);v=x;n=0
  while v in U:
   U.remove(v);v=p[v];n+=1
  assert v==x;A[n]+=1
 return tuple(sorted(A.items()))

H=list(pairings(tuple(range(12))))
raw=len(H)
assert len(set(H))==raw
Q=sorted({min(move(q,p)for p in W)for q in H})
S=Counter(map(cycle,G))
TOTAL=0
for q in Q:
 A=set()
 for p in W:
  if move(q,p)==q:
   A.add(tuple(q.index(tuple(sorted((p[a],p[b]))))for a,b in q))
 B=Counter(map(cycle,A))
 fixed=sum(m*B[t]*prod(k**i*factorial(i)for k,i in t)for t,m in S.items())
 n,r=divmod(fixed,len(G)*len(A));assert not r
 print(q,'induced stabilizer',len(A),'label orbits',n)
 TOTAL+=n
assert len(Q)==10 and TOTAL==115
print('raw pairings',raw,'unlabelled orbits',len(Q),'labelled assignment orbits',TOTAL)
