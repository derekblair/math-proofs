from pathlib import Path
from itertools import accumulate,combinations
from blind import setup,DOM,TYPES
from reuse import canon,parts
from zs import Sat
import ast,sys
k,m=map(int,sys.argv[1:3]);G=tuple(map(int,Path('breaks.txt').read_text().splitlines()[k]));n=int(sys.argv[3])
B=tuple(accumulate((0,)+G[:-1]));P={(x%15,r):i for i,(x,r) in enumerate(zip(B,G)) if i!=m}
T,_,ok=setup(G,m);assert ok
S=Sat();D={i:DOM[r] for i,r in enumerate(G) if i!=m}
for i,W in D.items():
 S.support((i,),[(w,) for w in W])
 for a,b in combinations(W,2):S.nogood(((i,a),(i,b)))
for J,W in T:S.support(J,W)
N=set();keys=set()
for src in sys.argv[4:]:
 for l in Path(src).read_text().splitlines():
  K=ast.literal_eval(l);assert canon(K)==K
  keys.add(K)
  for J in parts(K):
   if all((a,r) in P and TYPES.index(f) in D[P[a,r]] for a,r,f in J):
    U=tuple(sorted((P[a,r],TYPES.index(f)) for a,r,f in J))
    if U not in N:S.nogood(U);N.add(U)
count=0;first=None
for _ in range(n):
 A=S.pick(D)
 if A is None:break
 assert all(tuple(A[i] for i in J) in W for J,W in T)
 assert all(any(A[i]!=a for i,a in J) for J in N)
 if first is None:first=tuple(TYPES[A[i]] if i!=m else 0 for i in range(15))
 count+=1;S.nogood(tuple(A.items()))
print('keys',len(keys),'placements',len(N),'distinct table+nogood assignments sampled',count,'first',first)
