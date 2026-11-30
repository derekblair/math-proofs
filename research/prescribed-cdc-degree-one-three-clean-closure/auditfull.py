from functools import lru_cache
from itertools import product,permutations
from collections import Counter
from pathlib import Path
import json
from audit import isgood
D=(1,2,3); B=(0,1); CC=list(permutations(D))
def loop(edges,kind,at):
 incidence=[[] for _ in range(10)]
 for i,(a,b) in enumerate(edges):
  incidence[a].append((i,0,b));incidence[b].append((i,1,a))
 def trialF():
  for v in product(CC,repeat=4):
   H=[[-1,-1] for _ in range(9)]
   for x in range(6,10):
    for (i,d,_),h in zip(incidence[x],v[x-6]):H[i][d]=h
   def passQ(i,x,y):
    return kind[i]==2 or (x==y)==(kind[i]==0)
   e=[i for i,(x,y) in enumerate(edges) if x>=6 and y>=6 and i!=at]
   if not all(passQ(i,*H[i]) for i in e):continue
   tmp=[]
   for l in range(6):
    i,d,_=incidence[l][0];tmp.append(D if i==at else tuple(h for h in D if passQ(i,h,H[i][1-d])))
   for q in product(*tmp):
    if not dual(q):continue
    for l in range(6):
     i,d,_=incidence[l][0];H[i][d]=q[l]
    yield tuple((x-1)*3+y-1 for x,y in H)
 P=tuple(sorted(set(trialF()),reverse=True));J=[i for i in range(9) if kind[i]]
 def child(x,p):
  ans=[]
  for i,d,y in incidence[x]:
   if y!=p:
    ans+=child(y,x);ans.append((x,y,i,d))
  return ans
 a,b=edges[at];L=child(a,b)+child(b,a)
 def cut(C):
  low=[[0,4] if x<6 else [0,0] for x in range(10)]
  for x,y,i,d in L:
   W=C[i][1]
   for s in B:low[x][s]+=min(low[y][t]+W[2*t+s if d else 2*s+t] for t in B)
  spec=C[at][1]
  return min(low[a][p]+low[b][q]+spec[4*r+2*p+q] for r,p,q in product(B,repeat=3))
 def job(S):
  if cut(S)<3:return 'cut'
  for t in P:
   p=0
   for i in J:
    z=S[i][0][t[i]]
    if not z:break
    if z==3:p|=2
    elif z==2:p^=1
   else:
    if p:return 'good'
  return 'hard'
 return job
dual=lru_cache(None)(isgood)
if __name__=='__main__':
 normal,special=json.loads(Path('audit-catalog.json').read_text())
 results=Counter()
 for num,(E,kind) in enumerate(reversed(json.loads(Path('riskyflags.json').read_text()))):
  edges=[tuple(map(int,p.split(','))) for p in E]
  c=Counter()
  for at in reversed(range(9)):
   if not kind[at]:continue
   fun=loop(edges,kind,at)
   for S in product(*(special[z] if i==at else normal[z] for i,z in enumerate(kind))):
    v=fun(S);c[v]+=1
    if v=='hard':raise ValueError((E,kind,at,S))
  for k,t in c.items():results[kind.count(2),k]+=t
  if num%10==0: print(num,dict(c),flush=True)
 print('exact counts',sorted(results.items()))
