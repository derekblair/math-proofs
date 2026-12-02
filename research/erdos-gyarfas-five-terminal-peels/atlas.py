from collections import Counter,defaultdict
from itertools import combinations
import sys,json

def paths(g,i,j,bs=0):
 if i==j:
  yield (1<<i,0)
  return
 bs|=1<<i
 for u in g[i]:
  if not (bs>>u)&1:
   for m,r in paths(g,u,j,bs):yield m|(1<<i),r+1
def records(first,second,limit):
 C=Counter();examples={}
 for q,T in [(2,(0,1)),(3,(0,2)),(4,(2,3))]:
  R=(0,1);ports=set(R+T)
  need=[(int(i in R)^int(i in T)) if i<q else 3 for i in range(limit)]
  for n in range(q,limit+1):
   E=list(combinations(range(n),2))
   for mask in range(1<<len(E)):
    G=[[] for _ in range(n)];l=[]
    for i,(a,b) in enumerate(E):
     if mask>>i&1:G[a].append(b);G[b].append(a);l.append((a,b))
    if any(len(v)<d for v,d in zip(G,need)):continue
    def dyadic_local():
     for p in range(n):
      for r in G[p]:
       if r<p:continue
       if any(d in (3,7) for m,d in paths(G,p,r)):return True
     return False
    if dyadic_local():continue
    if any(d not in first for m,d in paths(G,*R)) or any(d not in second for m,d in paths(G,*T)):continue
    off=set()
    for a,b in (T,T[::-1]):
     for m,r in paths(G,R[0],a):
      if any(m>>p&1 for p in ports-{R[0],a}):continue
      for s,t in paths(G,R[1],b):
       if m&s or any(s>>p&1 for p in ports-{R[1],b}):continue
       off.add(r+t)
    assert off, (q,n,l)
    K=(q,n,tuple(sorted(off)));C[K]+=1;examples.setdefault(K,l)
 return C,examples
if __name__=='__main__':
 for sep in (False,True):
  C,E=records({3,4},{2} if sep else {3,4},6 if sep else 7)
  print('mixed' if sep else 'trim/trim')
  for k,v in sorted(C.items()): print(*k,v,E[k])
