from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import json,sys

def verify(links):
 Z=[]
 for k,E in enumerate(links):
  if k==4:continue  # kind 4 degree 2 is BASE
  N=[{b if a==i else a for a,b in E if i in (a,b)} for i in range(8)]
  for w,H in enumerate(N):
   if len(H)!=2:continue
   F=set(range(8))-H-{w}
   c={v:2-len(N[v]&H) for v in F}
   assert list(c.values()).count(2)<=1
   B=[(a,b) for a,b in E if a in F and b in F and c[a] and c[b]]
   for T in combinations_with_replacement(B,3):
    z=Counter(v for e in T for v in e)
    if all(z[v]<=c[v] for v in F):Z.append((k,w,T))
 assert Z==[(5,3,((1,4),(2,5),(4,7))),(5,4,((0,3),(2,5),(3,6)))]
 print(Z)
if __name__=='__main__':
 p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'local-data.json'
 verify(json.loads(p.read_bytes())['marked8'])
