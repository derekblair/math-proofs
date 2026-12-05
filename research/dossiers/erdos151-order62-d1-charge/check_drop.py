"""Replay kind5 unit-slot removal with Fraction arithmetic, no solver."""
from itertools import combinations,combinations_with_replacement,permutations
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
import json,sys
from h14_data import links,J,payload
name='drop'
A={(m,r,tuple(D),z):R for m,r,D,z,R in payload[name]}

pol={'base':{(0,4),(1,4),(3,3),(4,2)},'H13':{(0,2),(0,4),(1,3),(1,4),(3,2),(3,3),(4,2),(4,3)}}
@cache
def P(m,d):
 O=set()
 for k,L in enumerate(links):
  if (k,d) in pol[m]:continue
  E={frozenset(q) for q in L}
  for w in range(8):
   N={v for v in range(8) if frozenset((w,v)) in E}
   if len(N)!=d:continue
   for Q in permutations(N):
    M=tuple(sorted(sum(1<<j for j,e in enumerate(Q) if frozenset((e,v)) in E)
       for v in set(range(8))-N-{w}))
    O.add(M)
 return O
seen=set();count=Counter()
for m in pol:
 for r,S in J.items():
  if m=='base' and r not in (19,35):continue
  N=[tuple(j for j in range(9) if S[u]>>j&1) for u in range(9)]
  for d0 in (range(3) if m=='base' else range(1)):
   for D in combinations_with_replacement(range(9),d0):
    T={u:P(m,len(N[u])) for u in range(9) if u not in D}
    tags={u:{k for v in q for k in v} for u,q in T.items()}
    nb={p:i+11 for i,p in enumerate(sorted((u,k) for u,b in tags.items() for k in b))}
    for z in {-1,9,*D}:
     K=(m,r,D,z);seen.add(K)
     R=A[K];kind=R[0];count[m,kind]+=1
     if kind=='empty':assert not all(T.values());continue
     if kind=='feasible':
      assert m=='H13' and r in (1,38) and z==-1;continue
     assert kind=='ray'
     y=list(map(Fraction,R[1]));assert len(y)==len(nb)+11
     for u,Q in T.items():
      for q in Q:assert y[u]-sum(y[nb[u,k]] for k in q)>=0
     for E in ((3,4) if z==-1 else (3,)):
      for k in range(E-3,E+1):
       for V in combinations(range(9),k):
        M=[(u,sum(1<<j for j,v in enumerate(N[u]) if v in V)) for u in V if u in T]
        if not all(k in nb for k in M):continue
        assert y[9]+int(E==4)*y[10]+sum(y[nb[k]] for k in M)+sum(y[u] for u in V if u not in T)>=0
     assert sum(y[u]*(1 if u in T else 7-len(N[u])+D.count(u)-int(u==z))
                for u in range(9))+17*y[9]+int(z==-1)*y[10]<0
assert seen==set(A)
print(dict(count))
