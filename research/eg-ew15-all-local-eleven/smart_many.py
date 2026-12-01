from csp_many import setup,domains
from weld_strong_extra import test
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys,time

def models(G,trs,wild,dec,extra):
 @lru_cache(None)
 def close(F):
  ok,n=test(G,F,extra)
  S['quotient nodes']+=n
  return not ok
 S=Counter(); dead={}; start=time.monotonic()
 def learn(F):
  # Repeatedly remove irrelevant assigned faces; only learn a clause after exact confirmation.
  z=list(F)
  for i in range(15):
   old=z[i]
   if not old:continue
   z[i]=0
   if not close(tuple(z)):z[i]=old
  N=tuple((i,f) for i,f in enumerate(z) if f)
  dead[N]=None
  S['learned']+=1
  S[f'core{len(N)}']+=1
 def search(D,trs):
  while True:
   E=list(D)
   nxt=[]
   for J,tbl in trs:
    ok=tuple(w for w in tbl if all(w[k] in D[j] for k,j in enumerate(J)))
    if not ok:return
    for k,j in enumerate(J):E[j]=E[j]&{w[k] for w in ok}
    if len(ok)!=1:nxt.append((J,ok))
   for N in dead:
    pending=-1
    for j,f in N:
     d=D[j]
     if f not in d:pending=-2;break
     if len(d)>1:
      if pending>=0:pending=-2;break
      pending=j
    if pending==-1:S['cache close']+=1;return
    if pending>=0:
     E[pending]=E[pending]-{next(f for i,f in N if i==pending)}
   E=tuple(E)
   if E==D:break
   D,trs=E,nxt
  F=tuple(next(iter(d)) if len(d)==1 and i not in wild else 0 for i,d in enumerate(D))
  k=sum(x!=0 for x in F)
  S['nodes']+=1
  if S['nodes']%5000==0: print('progress',G,dict(S),round(time.monotonic()-start),file=sys.stderr,flush=True)
  if k>=3 and close(F):learn(F);return
  if k==15-len(wild):yield F;return
  _,i=min((len(d),i) for i,d in enumerate(D) if len(d)>1)
  for a in sorted(D[i]):yield from search(D[:i]+({a},)+D[i+1:],nxt)
 yield from search(tuple({0} if i in wild else ({10} if i in dec else set(domains[g])) for i,g in enumerate(G)),trs)
 print(G,dict(S),round(time.monotonic()-start),file=sys.stderr,flush=True)
if __name__=='__main__':
 from itertools import accumulate,combinations
 from collections import Counter
 q,m=map(int,sys.argv[1:3]); S=Counter()
 for k,l in enumerate(Path('breaks.txt').read_text().splitlines()):
  if k%m!=q:continue
  G=tuple(map(int,l));B=tuple(accumulate((0,)+G[:-1]))
  pairs=[]
  for i,g in enumerate(G):
   if g!=5:continue
   j=(B[i]+2+15)%30
   if j in B and G[B.index(j)]==1:pairs.append((i,B.index(j)))
  for n in (2,3):
   for W in combinations(pairs,n):
    starts=[B[i]%15 for i,j in W]
    if any(min((a-b)%15,(b-a)%15)<4 for a,b in combinations(starts,2)):continue
    S['scopes'+str(n)]+=1
    dec=frozenset(i for i,j in W);wild=frozenset(j for i,j in W)
    assert len(dec)==len(wild)==n and not dec.intersection(wild)
    P=setup(G,wild)
    if not P:continue
    _,t=P
    extra=tuple((15+(a+1)%15,15+(a+4)%15) for a in starts)
    r=0
    for z in models(G,t,wild,dec,extra):
     print(k,l,W,''.join('X' if f==10 else str(f) for f in z));S['residuals']+=1;r+=1
    print('#branch',k,W,r,file=sys.stderr,flush=True)
 print(S,file=sys.stderr,flush=True)
