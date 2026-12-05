"""Exact solver-free verification of quarter-credit lower bounds."""
from data import J as J0, rays
from itertools import combinations,permutations,combinations_with_replacement
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
import json,sys
from data import links
A={(r,tuple(D),z):R for r,D,z,R in rays()['weighted-cert']}
J={r:v['S'][:9] for r,v in enumerate(J0)
   if tuple(v[k] for k in ('ambient_T','core_T','ambient_link','deg'))==(14,14,14,12)}
W={(0,2):2,(0,4):4,(1,4):4,(3,2):2,(3,3):4,(4,2):4,(5,2):1,(5,3):2}
BASE={(0,4),(1,4),(3,3),(4,2)}
FULL={(0,2),(0,4),(1,3),(1,4),(3,2),(3,3),(4,2),(4,3)}
def cred(k,d,u,D,N):
    h=len(set(D)&set(N[u]))
    if h==0 and (k,d) in FULL:return 4
    if h<=1:return W.get((k,d),0)
    return 4*int((k,d) in BASE)
@cache
def P(d):
 O=set()
 for k,L in enumerate(links):
  E={frozenset(q) for q in L}
  for w in range(8):
   N={v for v in range(8) if frozenset((w,v)) in E}
   if len(N)!=d:continue
   for Q in permutations(N):
    M=tuple(sorted(sum(1<<j for j,e in enumerate(Q) if frozenset((e,v)) in E)
       for v in set(range(8))-N-{w}))
    O.add((k,M))
 return O
seen=set();count=Counter();rows={}
for r,S in J.items():
 N=[tuple(j for j in range(9) if S[u]>>j&1) for u in range(9)]
 rows[r]=Counter()
 for D in combinations_with_replacement(range(9),2):
  for z in (-1,9,*sorted(set(D))):
   T={u:P(len(N[u])) for u in range(9) if u not in D or (u==z and D.count(u)==1)}
   tags={u:{p for _,v in q for p in v} for u,q in T.items()}
   nb={p:i+11 for i,p in enumerate(sorted((u,k) for u,L in tags.items() for k in L))}
   K=(r,D,z);seen.add(K);R=A[K];k=R[0]
   t=k if k in ('empty','ray') else ('pays' if Fraction(k)>3 else 'weak')
   count[t]+=1;rows[r][t]+=1
   if k=='empty':assert not all(T.values());continue
   y=list(map(Fraction,R[1]));assert len(y)==len(nb)+11
   for u,Q in T.items():
    for i,L in Q:
     v=y[u]-sum(y[nb[u,p]] for p in L)
     assert v>=0 if k=='ray' else v<=cred(i,len(N[u]),u,D,N)
   for E in ((3,4) if z==-1 else (3,)):
    for i in range(E-3,E+1):
     for V in combinations(range(9),i):
      if i==E and all(u in T for u in V) and not any(v in N[u] for u,v in combinations(V,2)):continue
      M=[(u,sum(1<<j for j,e in enumerate(N[u]) if e in V)) for u in V if u in T]
      if not all(p in nb for p in M):continue
      v=y[9]+int(E==4)*y[10]+sum(y[nb[p]] for p in M)+sum(y[u] for u in V if u not in T)
      assert v>=0 if k=='ray' else v<=0
   b=sum(y[u]*(1 if u in T else 7-len(N[u])+D.count(u)-int(u==z)) for u in range(9))+17*y[9]+int(z==-1)*y[10]
   assert b<0 if k=='ray' else b==Fraction(k)
assert seen==set(A)
print(dict(count))
for k, d in rows.items():print(k,dict(d))
