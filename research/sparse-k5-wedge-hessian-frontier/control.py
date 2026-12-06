from itertools import combinations
import random
from rank import edge
r=random.Random(770245)
tot={'path':0,'cycle':0}
for t in range(39):
 n=11+t%3
 G={edge(v,(v+1)%n):r.choice((-2,-1,1,2)) for v in range(n)}
 if t%3:G[edge(0,9)]=r.choice((-2,-1,1,2))
 if t%5:G[edge(2,6)]=r.choice((-2,-1,1,2))
 A=[[] for _ in range(n)]
 for (u,v),w in G.items():A[u].append((v,w));A[v].append((u,w))
 P=C=F=H=D=0;S=[0]*n
 def finish(a,w,cycle):
  global P,C,F,H,D
  if cycle:C+=w
  else:P+=w
  z=w*(20 if cycle else 1);F+=z;D+=len(a)*z
  es=[edge(u,v) for u,v in zip(a,a[1:]+(a[:1] if cycle else ()))]
  assert len(es)==10
  H+=z*sum(bool(set(e)&set(f)) for e,f in combinations(es,2))
  for v in range(n):
   d=sum(v in e for e in es);S[v]+=z*d*(d-1)//2
 def dfs(a,seen,w):
  if len(a)==10 and a[0]==min(a) and a[1]<a[-1] and (x:=edge(a[0],a[-1])) in G:
   finish(a,w*G[x],True)
  if len(a)==11:
   if a[0]<a[-1]:finish(a,w,False)
   return
  for v,z in A[a[-1]]:
   if v not in seen:dfs(a+(v,),seen|{v},w*z)
 for v in range(n):dfs((v,),{v},1)
 assert H==9*P+200*C and F==P+20*C and 10*F-H==P
 assert sum(S)==H and D-10*F==P and 20*F-D==H
 tot['path']+=bool(P);tot['cycle']+=bool(C)
assert all(tot.values())
print('39 literal signed wedge/deletion hosts; nonzero signed counts',tot)
