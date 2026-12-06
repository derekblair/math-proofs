"""C5 independent exact orbit and color controls."""
from itertools import combinations,permutations
from pathlib import Path
from collections import Counter
from sys import argv
Z=list(combinations(range(5),2)); idx={u:i for i,u in enumerate(Z)}
K=[(i,j)for i,j in combinations(range(10),2) if not(set(Z[i])&set(Z[j]))]
ki={u:i for i,u in enumerate(K)}
def perm_edge(p):
 return tuple(idx[tuple(sorted((p[a],p[b])))]for a,b in Z)
APP={perm_edge(p):p for p in permutations(range(5))}
PAIR=[[]for _ in Z]
for i,(u,v) in enumerate(K):
 PAIR[u].append((v,i));PAIR[v].append((u,i))
def match(u):
 if not u:yield 0;return
 m=min(u)
 for j,k in PAIR[m]:
  if j in u:
   for v in match(u-{m,j}):yield v|1<<k
n=0; ct=Counter()
D=Path(argv[2] if len(argv)>2 else 'c5-charts');D.mkdir(exist_ok=True)
B=[0]*5+[1<<i for i in range(5)for _ in range(3)]+[sum(1<<i for i in c)for j in (2,3)for c in combinations(range(5),j)]
for line in Path(argv[1] if len(argv)>1 else 'c5-zerocharts.txt').read_text().splitlines():
 q=tuple(map(int,line.split()))
 C=[list(match(set(range(10))-{q[i]for i,(a,b)in enumerate(Z)if z in (a,b)})) for z in range(5)]
 def rec(z,used,S):
  if z==5: yield tuple(S);return
  for x in C[z]:
   if not x&used:yield from rec(z+1,used|x,S+[x])
 M=sorted(set(rec(0,0,[])))
 ct[len(M)]+=1
 if not M:continue
 # Stabilizer: beta(q(e)) = q(alpha(e)); transported color at alpha(z).
 for m in M:
  orbit=set()
  for a,ap in APP.items():
   b=[None]*10
   for i,x in enumerate(q):b[x]=q[a[i]]
   b=tuple(b)
   if b not in APP:continue
   action=[ki[tuple(sorted((b[u],b[v])))]for u,v in K]
   T=[None]*5
   for z,x in enumerate(m):
    T[ap[z]]=sum(1<<j for i,j in enumerate(action)if x>>i&1)
   orbit.add(tuple(T))
  assert set(orbit)<=set(M) and m in orbit
  if m!=min(orbit):continue
  color=[next(z for z,x in enumerate(m)if x>>i&1)for i in range(15)]
  (D/f'{n:02}.txt').write_text('5\n'+' '.join(map(str,B))+'\n'+line+'\n'+' '.join(map(str,color))+'\n')
  n+=1
print('C5 exact coupled colors',ct,'orbits after stabilizers',n)
assert n==16
