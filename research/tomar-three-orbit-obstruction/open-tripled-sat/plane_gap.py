"""Extra plane-directed test, deliberately not a requirement in abstract Tomar 8.2."""
from collections import Counter
from itertools import product,combinations
from pathlib import Path
import json,sys

def gap(R):
 assert len(R)==3
 keys=[]
 for A in R:
   keys.append([set(map(tuple,a))for a in A])
 E={(i,j,a,b)for i,j in combinations(range(3),2)for a,b in product(range(9),repeat=2)
     if not (keys[i][a]&keys[j][b])}
 assert len(E)==81
 assert all(sum((i,j,a,b) in E for b in range(9))==3 for i,j in combinations(range(3),2)for a in range(9))
 assert all(sum((i,j,a,b) in E for a in range(9))==3 for i,j in combinations(range(3),2)for b in range(9))
 T={}
 for (x,y,z) in product(range(9),repeat=3):
  e={(0,1,x,y),(0,2,x,z),(1,2,y,z)}
  if e<=E:T[x,y,z]=e
 d=Counter(e for tri in T.values()for e in tri)
 f=Counter(d[e]for e in E)
 missing=sorted(e for e in E if d[e]==0)
 if missing:return len(T),sorted(f.items()),missing,None
 def solver(F):
  if not F:return ()
  e=min(F,key=lambda e:sum(e in t and t<=F for t in T.values()))
  for x,t in T.items():
   if e in t and t<=F:
    ret=solver(F-t)
    if ret is not None:return (x,*ret)
  return None
 return len(T),sorted(f.items()),missing,solver(E)

if __name__=='__main__':
 W=json.loads(Path(sys.argv[1]).read_text())
 print(gap(W['orthogonal']))
