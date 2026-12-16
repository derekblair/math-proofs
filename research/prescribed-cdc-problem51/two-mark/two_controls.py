"""Independent literal instances cross-check every abstract branch and path type."""
import twomark_types as A
from functools import cache
from itertools import product
from collections import deque
branches={A.station(b):b for b in A.B} # noninjective states have same definition
@cache
def pattern(w):
 if A.W[w] is None:return ()
 p,s=A.W[w];return pattern(p)+(branches[s],)

def materialize(W):
 n=6;E=[]; mark={}
 # Vertices 0,1 are ports, vertices 2,3 are mark terminals (not used
 # in the open physical tree), 4,5 are pinned-cut source and sink.
 def branch(u,b):
  nonlocal n
  v=n;n+=1;E.append((u,v))
  P=A.B[b]
  if len(P)==1:mark[v]=2 if P[0]=='A' else 3
  else:
   for r in P:branch(v,r)
 prev=0
 for b in W:
  u=n;n+=1;E.append((prev,u));branch(u,b);prev=u
 E.append((prev,1))
 return n,E,mark

def literal_flow(n,E,mark):
 # Direct recursive enumeration of every proper edge labeling of the
 # open trivalent tree. Leaves sum colors for mark A, never by transfer.
 D=[[]for _ in range(n)]
 for a,b in E:D[a].append(b);D[b].append(a)
 def rec(p,v,c):
  if v==1:yield c,0;return
  if v in mark:yield 0,(c if mark[v]==2 else 0);return
  a,b=[q for q in D[v]if q!=p]
  x,y=[q for q in (1,2,3)if q!=c]
  for e,f in ((x,y),(y,x)):
   for i,j in rec(v,a,e):
    for k,l in rec(v,b,f):
     assert not (i and k)
     yield i or k,j^l
 out=[0]*9
 for p in (1,2,3):
  for q,f in rec(0,D[0][0],p):out[(p-1)*3+q-1]|=1<<f
 return tuple(out)

def direct_cut(n,E,mark,pl,pr,a,b):
 rows=[{}for _ in range(n)]
 def put(x,y,c):
  if x==y:return
  rows[x][y]=rows[x].get(y,0)+c;rows[y][x]=rows[y].get(x,0)+c
 for x,y in E:put(mark.get(x,x),mark.get(y,y),1)
 for v,s in zip((0,1,2,3),(pl,pr,a,b)):put(4+s,v,4)
 for k in range(4):
  parent={4:4};Q=deque([4])
  while Q and 5 not in parent:
   u=Q.popleft()
   for v,c in rows[u].items():
    if c and v not in parent:parent[v]=u;Q.append(v)
  if 5 not in parent:return k
  u=5
  while u!=4:
   v=parent[u];rows[v][u]-=1;rows[u][v]+=1;u=v
 return 4

for n_mode,mode in enumerate(A.W):
 R,C=mode; W=pattern(mode);M=materialize(W)
 assert literal_flow(*M)==R,(n_mode,R)
 assert C[0]==min(2,len(W))
 for u,v in product(range(2),repeat=2):
  assert direct_cut(*M,u,v,1,0)==C[1+2*u+v]
  exp=C[0]if not (u or v) else int(u!=v)
  assert direct_cut(*M,u,v,1,1)==exp
print('all 66 explicit macroedge representatives agree with direct edge-color enumeration and unit-flow terminal cuts')
