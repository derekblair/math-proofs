"""Canonical depth labels derived from the two normalized six-plane graphs."""
from itertools import combinations
from pathlib import Path
M=lambda T:sum(1<<v for v in T)
P=list(combinations(range(6),2))
T=list(combinations(range(6),3))
V=[]
for name in ['A6','MIX']:
 if name=='A6':
  G={(0,1),(2,3),(4,5)};F=set()
  four=[tuple(i for i in range(6)if i not in g)for g in sorted(G,reverse=True)]
  r1=[1<<i for i in range(6)]
 else:
  G={(0,1)};F={(2,3),(3,4),(4,5),(2,5)}
  four=[(0,1,2,4),(0,1,3,5)]
  r1=[1<<i for i in range(6)]+[1<<i for i in range(2,6)]
 n0=5 if name=='A6' else 4
 X=[0]*n0+r1+[M(p)for p in P if p not in F]+[M(p)for p in sorted(G)]+[M(t)for t in T if not any(set(t)<=set(a)for a in four)]+list(map(M,four))
 assert len(X)==40
 assert all(sum(x>>p&1 for x in X)==13 for p in range(6))
 expected=list(map(int,Path(name+'.txt').read_text().split()))
 assert expected[0]==6
 # The published inputs choose a fixed within-depth ordering; check exact same multiset.
 assert sorted(expected[1:])==sorted(X)
 print(name,'40 literal atoms, depths',tuple(sum(x.bit_count()==k for x in X)for k in range(6)))
