from itertools import permutations,product
from collections import Counter
import re,json,sys

N=int(sys.argv[1])
def edge(x,y):return min(x,y),max(x,y)
def graph6(s):
 B=[int(x) for c in s.strip()[1:] for x in f'{ord(c)-63:06b}'];k=0;E=[]
 for j in range(N):
  for i in range(j):
   if B[k]:E.append((i,j))
   k+=1
 return sorted(E)
def cyc(E):
 A=[[] for _ in range(N)]
 for x,y in E:A[x].append(y);A[y].append(x)
 assert all(len(r)==2 for r in A)
 seen=set();C=[]
 for i in range(N):
  if i in seen:continue
  p=-1;u=i;c=[]
  while u not in seen:
   c.append(u);seen.add(u);v=next(x for x in A[u] if x!=p);p,u=u,v
  C.append(c)
 return sorted(C,key=lambda c:(len(c),c))
def factors(E):
 deg=[0]*N;rem=[4]*N
 def f(k,S):
  if k==len(E):
   a=[E[i]for i in S];b=[x for i,x in enumerate(E)if i not in S]
   yield cyc(a),b
   return
  u,v=E[k];rem[u]-=1;rem[v]-=1
  if deg[u]+rem[u]>=2 and deg[v]+rem[v]>=2:yield from f(k+1,S)
  if deg[u]<2 and deg[v]<2:
   deg[u]+=1;deg[v]+=1
   if deg[u]+rem[u]>=2 and deg[v]+rem[v]>=2:yield from f(k+1,S+[k])
   deg[u]-=1;deg[v]-=1
  rem[u]+=1;rem[v]+=1
 return f(0,[])
def adj(L):
 g=[[] for i in range(N*(len(L)+1))]
 for k,E in enumerate(L):
  for i,j in E:
   a=N*k+i;b=N*(k+1)+j;g[a].append(b);g[b].append(a)
 return g

def edges_of(c):
 return [(c[i], c[(i+1)%len(c)]) for i in range(len(c))]
def append_l(E):
 return [(x,k) for k, (a,b) in enumerate(E) for x in (a,b)]
def prepend_l(E):
 return [(k,x) for k, (a,b) in enumerate(E) for x in (a,b)]
def inherited(E,right=True):
 A=[[]for _ in range(N)]
 for i,j in E:
  if not right:i,j=j,i
  A[j].append(i)
 return [edge(*r) for r in A]

def bans(L):
 g=adj(L);off=len(L)*N
 forbid=set()
 for i in range(N):
  r=off+i
  def go(u,d,seen):
   if d in (2,6) and u>=off:forbid.add(edge(i,u-off))
   if d==6:return
   for v in g[u]:
    if not seen>>v&1:go(v,d+1,seen|1<<v)
  go(r,0,1<<r)
 return forbid

def cycle_new(L):
 g=adj(L);off=(len(L))*N
 for root in range(off,off+N):
  def go(v,d,seen):
   if d in (3,7) and root in g[v]:return True
   if d==7:return False
   return any(not (seen>>u&1) and go(u,d+1,seen|1<<u) for u in g[v] if u<off or u>root)
  if go(root,0,1<<root):return True
 return False

