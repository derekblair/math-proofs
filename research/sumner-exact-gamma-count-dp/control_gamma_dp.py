#!/usr/bin/env python3
from collections import Counter
from itertools import product
from random import Random
from math import prod
from time import monotonic
from gamma_dp import histogram
def oracle(A,Ek=None,M=None):
 n=len(A)
 H=[u for u in range(n) if len(A[u])>1]
 E=[(u,v) for u in H for v in sorted(A[u]) if u<v and len(A[v])>1]
 leaf=[[v for v in A[u] if len(A[v])==1]for u in H]
 def min_dir(O):
   best=10**9
   for r in range(n):
      parent={r:-1};order=[r]
      down=[]
      for u in order:
        for v in A[u]:
          if v==parent[u]:continue
          parent[v]=u;order.append(v)
          if (v,u) in O:down.append((v,u))
      used=set(v for xy in down for v in xy);UF={u:u for u in used}
      def find(u):
       while UF[u]!=u:u=UF[u]
       return u
      for u,v in down:UF[find(v)]=find(u)
      comp=len({find(u) for u in used})
      src=len({u for u,v in down}-{v for u,v in down})
      best=min(best,len(down)+src-comp)
   return best
 Q=Counter(); rejected=[]
 for S in product((1,-1),repeat=max(0,len(E)-1)):
  O={(u,v) if e==1 else (v,u) for (u,v),e in zip(E,(1,)+S)}
  for Qs in product(*(range(len(L)+1) for L in leaf)):
   T=set(O)
   for u,L,b in zip(H,leaf,Qs):
    T.update((v,u) if i<b else (u,v) for i,v in enumerate(L))
   fg=(min_dir(T),min_dir({(v,u) for u,v in T})); Q[fg]+=1
   if M is not None and len(A)+sum(map(len,leaf))-1+min(fg)>M:
    rejected.append(sum(((u,v) in T)<<j for j,(u,v) in enumerate(Ek)))
 assert sum(Q.values())==(1<<max(0,len(H)-2))*prod(len(L)+1 for L in leaf)
 return Q if M is None else (Q,rejected)
if __name__=="__main__":
 R=Random(20061202);c=Counter();sig=Counter();mass=0;t=monotonic()
 for n in range(3,11):
  for rep in range(36):
   P=[R.randrange(n) for _ in range(n-2)]
   A=[[] for _ in range(n)]
   d=[1+P.count(i) for i in range(n)]
   def add(u,v):A[u].append(v);A[v].append(u)
   for v in P:
    u=d.index(1);add(u,v);d[u]-=1;d[v]-=1
   u,v=[i for i in range(n) if d[i]==1];add(u,v)
   res=histogram(A)
   assert res==oracle(A),(A,res,oracle(A))
   c[n]+=1;mass+=sum(res.values())
   L=tuple(sorted(sum(len(A[v])==1 for v in a) for a in A if len(a)>1))
   sig[n,sum(L),L]+=sum(res.values())
 for k,v in sorted(sig.items()):print('leaf_signature',k,'exact_labels',v)
 print(dict(c),'grouped labels',mass,'exact joint histograms PASS','wall_s',round(monotonic()-t,6))
