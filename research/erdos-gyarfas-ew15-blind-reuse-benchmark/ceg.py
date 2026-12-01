from pathlib import Path
from collections import Counter
from itertools import accumulate,combinations
from functools import cache
from blind import setup,DOM,TYPES
from reuse import canon,parts
from weld_strong import query
from zs import Sat
import ast,sys
k,m=map(int,sys.argv[1:3]);G=tuple(map(int,Path('breaks.txt').read_text().splitlines()[k]))
B=tuple(accumulate((0,)+G[:-1]));P={(x%15,r):i for i,(x,r) in enumerate(zip(B,G)) if i!=m}
T,n,ok=setup(G,m);assert ok
S=Sat();D={i:DOM[r] for i,r in enumerate(G) if i!=m};print('setup',n,len(T),flush=True,file=sys.stderr)
for i,X in D.items():
 S.support((i,),[(x,) for x in X])
 for a,b in combinations(X,2): S.nogood(((i,a),(i,b)))
for J,W in T:S.support(J,W)
stats=Counter();seen=set();applied=set()
def add(K,seed=False):
 assert canon(K)==K
 if K in seen:return
 seen.add(K)
 for J in parts(K):
  if all((a,r) in P and TYPES.index(f) in D[P[a,r]] for a,r,f in J):
   U=tuple(sorted((P[a,r],TYPES.index(f)) for a,r,f in J))
   if U not in applied:
    S.nogood(U);applied.add(U);stats['seed_clause' if seed else 'new_clause']+=1
 if not seed:print(K,flush=True)
for l in Path(sys.argv[3]).read_text().splitlines():
 K=ast.literal_eval(l);assert not query(K)[0];add(K,True)
@cache
def close(F):
 if not F:return False
 x,n=query(canon(F));stats['quotients']+=n
 return not x
while True:
 A=S.pick(D)
 if A is None:
  print('UNSAT',dict(stats),len(seen),len(applied),file=sys.stderr,flush=True);break
 stats['sat_models']+=1
 assert all(tuple(A[i] for i in J) in W for J,W in T)
 M=tuple((B[i]%15,G[i],TYPES[a]) for i,a in sorted(A.items()))
 f=None
 for i in range(3,len(M)+1):
  if close(M[:i]):f=M[:i];break
 if f is None:
  print('RESIDUAL',M,dict(stats),file=sys.stderr,flush=True);break
 Y=list(f)
 for q in f:
  J=tuple(y for y in Y if y!=q)
  if close(J):Y=list(J)
 K=canon(tuple(Y));assert K not in seen;add(K)
 if stats['sat_models']%50==0:print('progress',dict(stats),file=sys.stderr,flush=True)
