from scout import tree,edge_splits
from random import Random
from functools import cache
def parity(E,B):
 n=sum(map(len,B)); k=len(B);grp={v:i for i,Q in enumerate(B)for v in Q}
 A=[[]for _ in range(2*n-2)]
 for u,v in E:A[u].append(v); A[v].append(u)
 def leaf(v,p):return p<<(2*grp[v])if grp[v]<k-1 else 0
 @cache
 def rec(u,v,p):
  if v<n:return frozenset([leaf(v,p)])
  q,r=(i for i in (1,2,3)if i!=p)
  x,y=(i for i in A[v]if i!=u)
  return frozenset(a^b for c,d in ((q,r),(r,q))for a in rec(v,x,c)for b in rec(v,y,d))
 return leaf(0,1) in rec(0,A[0][0],1)
def bridgeless(E,B):
 return all(any(0<sum(c>>u&1 for u in cyc)<len(cyc) for cyc in B)for c in edge_splits(E,sum(map(len,B))))
def trial(sizes,ntrial):
 R=Random(9814);n=sum(sizes)
 for f in range(ntrial):
  E=tree(n,R);P=list(range(n));R.shuffle(P);Q=[];j=0
  for t in sizes:Q.append(P[j:j+t]);j+=t
  if bridgeless(E,Q)and not parity(E,Q):
   print('not 4flow',sizes,f,E,Q,flush=True);return E,Q
 print('all pass or bridged',ntrial,sizes,flush=True)
if __name__=='__main__':
 for sizes in ((4,4,4,4),(4,4,4,6),(3,3,4,4),(3,4,4,4),(3,3,3,3)):
  trial(sizes,4000)
