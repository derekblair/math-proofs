from pathlib import Path
from collections import Counter
from itertools import accumulate,product,combinations
from pair import solve
import sys
from partial_cycles import run
from functools import lru_cache
import time
patterns={tuple(10 if x=='X' else int(x) for x in w):int(m) for w,a,b,c,m in map(str.split,Path('REPLAY.log').read_text().splitlines()) if int(m)}
sizes=(5,6,7,9,10)
domains={1:sizes,2:(6,7,9,10),3:(6,9,10),4:(10,),5:(10,)}
mode=[tuple(w for w,m in patterns.items() if m>>i&1) for i in range(4)]
def setup(G):
 B=tuple(accumulate((0,)+G[:-1]))
 incoming=tuple(next(j for j,(a,g) in enumerate(zip(B,G)) if (i-a)%30<g) for i in range(30))
 def e(i,s):return incoming[(i+s*15)%30]
 def s(i):return int(i%30 in B)
 trs=[]
 for i in range(15):
  si=s(i)
  J=(e(i-1,si),e(i-1,1-si),e(i,1-si),e(i-2,1-s(i-1)),e(i+1,1-s(i+1)))
  m=(s(i-1)==si)+2*(s(i+1)==si)
  assert len(set(J))==5
  tbl=tuple(w for w in mode[m] if all(w[k] in domains[G[j]] for k,j in enumerate(J)))
  if not tbl:return None
  trs.append((J,tbl))
 for i,j in combinations(range(15),2):
  r,q=G[i],G[j];d=(B[j]-B[i])%15
  tbl=tuple((f,h) for f,h in product(domains[r],domains[q]) if solve(r,f,d,q,h) is not None)
  if not tbl:return None
  trs.append(((i,j),tbl))
 return B,trs
def models(G,trs):
 @lru_cache(maxsize=10000)
 def kill(F):
  return bool(run(G,F))
 stats=Counter()
 begin=time.monotonic()
 def search(D,trs):
  while True:
   force=sum(x=={10} for x in D)
   if force>2:return
   if force==2:D=tuple(x-{10} if len(x)>1 else x for x in D)
   E=list(D)
   nxt=[]
   for J,tbl in trs:
    ok=tuple(w for w in tbl if all(w[k] in D[j] for k,j in enumerate(J)))
    if not ok:return
    for k,j in enumerate(J):E[j]=E[j]&{w[k] for w in ok}
    if len(ok)!=1:nxt.append((J,ok))
   E=tuple(E)
   if E==D:break
   D,trs=E,nxt
  F=tuple(next(iter(d)) if len(d)==1 else 0 for d in D)
  k=sum(f!=0 for f in F)
  stats['nodes']+=1
  if k>=3 and kill(F):
   stats['killed']+=1
   return
  if stats['nodes']%10000==0:print('search',G,dict(stats),round(time.monotonic()-begin),file=sys.stderr,flush=True)
  _,i=min((len(d),i) for i,d in enumerate(D) if len(d)>1) if any(len(d)>1 for d in D) else (0,-1)
  if i<0:yield tuple(next(iter(d)) for d in D)
  else:
   for a in sorted(D[i]):yield from search(D[:i]+({a},)+D[i+1:],nxt)
 yield from search(tuple(set(domains[g]) for g in G),trs)
 print(G,dict(stats),kill.cache_info(),round(time.monotonic()-begin),file=sys.stderr,flush=True)
if __name__=='__main__':
 S=Counter()
 q=int(sys.argv[1]) if len(sys.argv)>1 else 0
 m=int(sys.argv[2]) if len(sys.argv)>2 else 1
 for k,line in enumerate(Path('breaks.txt').read_text().splitlines()):
  if k%m!=q or sum(int(x)>=4 for x in line)>2:continue
  G=tuple(map(int,line)); P=setup(G)
  if P is None:S['setup impossible']+=1;continue
  B,trs=P;n=0
  for z in models(G,trs):
   print(k,line,''.join('X' if f==10 else str(f) for f in z))
   n+=1
  S['patterns completed']+=1;S['models']+=n
  print('#',k,n,file=sys.stderr,flush=True)
 print(S,file=sys.stderr,flush=True)
