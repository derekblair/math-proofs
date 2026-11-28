"""Exact old-chart automorphism coverage of the integer residual roster."""
from data import J as J0, rays
import json
from itertools import permutations,product,combinations
from fractions import Fraction
from pathlib import Path
from collections import Counter
J=J0
cases=[(r,tuple(D),z) for r,D,z,d in rays()['joint-duals'] if d[0]=='lower' and Fraction(d[1])<=3]
allkeys=set(cases)
roster={};auts={}
for r in sorted({k[0] for k in cases}):
 S=J[r]['S'][:9];E={(u,v) for u,v in combinations(range(9),2) if S[u]>>v&1}
 P=[tuple(u for u in range(9) if S[u].bit_count()==d) for d in sorted(set(x.bit_count() for x in S))]
 A=[]
 for m in product(*(permutations(C) for C in P)):
  q=[0]*9
  for C,M in zip(P,m):
   for u,v in zip(C,M):q[u]=v
  if {tuple(sorted((q[u],q[v]))) for u,v in E}==E:A.append(tuple(q))
 auts[r]=len(A)
 for k,D,z in cases:
  if r!=k:continue
  orbit={(r,tuple(sorted(q[u] for u in D)),q[z] if 0<=z<9 else z) for q in A}
  assert orbit<=allkeys
  roster.setdefault(min(orbit),set()).update(orbit)
assert set().union(*roster.values())==allkeys
O=[[a,sorted(b)] for a,b in sorted(roster.items())]
assert json.loads(json.dumps(O)) == json.loads(Path('orbit-coverage.json').read_text())
print('residual',len(cases),'orbits',len(O),'chart counts',dict(Counter(x[0][0] for x in O)), 'automorphisms',auts)
