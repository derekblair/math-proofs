"""Exact controls for no low-crossing balanced affine separator, even k=3."""
from fractions import Fraction as F
from itertools import combinations
from heapq import heappop, heappush
from collections import Counter
import sys

def model(N):
 pos=[]
 for i in range(3):
  j,h=[a for a in range(3) if a!=i]
  for r in range(N):
   s=8*64**(N-1-r)
   z=[0]*3
   z[j], z[h]= ((s,s//8) if r%2==0 else (s//8,s))
   pos.append(tuple(z))
 return pos

def realization(P,N):
 n=len(P);A=[[] for _ in range(n+6)]
 def arc(u,v,w):
  assert w>0
  A[u].append((v,w))
 M=max(max(z) for z in P)+N+1
 Q=[tuple(1+M+i%N+v for v in z) for i,z in enumerate(P)]
 T=3*M
 for u in range(n):
  if u%N+1<N:arc(u,u+1,1)
 for i in range(3):
  for v in range(n):
   if v//N!=i or v%N==0:arc(n+i,v,1+Q[v][i])
  last=(i+1)*N-1
  arc(last,n+3+i,T-1-Q[last][i])
 for i in range(3):
  S=n+i; dst=n+3+i
  d={S:0};nw={S:1};pq=[(0,S)]
  while pq:
   a,u=heappop(pq)
   if d[u]!=a:continue
   for v,w in A[u]:
    b=a+w
    if v not in d or b<d[v]:
     d[v]=b;nw[v]=nw[u];heappush(pq,(b,v))
    elif b==d[v]:nw[v]+=nw[u]
  assert d[dst]==T and nw[dst]==1
  assert all(d[v]==1+Q[v][i]<=T for v in range(n))
 return A

def verify(N):
 P=model(N);A=realization(P,N)
 xy=[(a-c,b-c) for a,b,c in P]
 roots=sorted({F(y2-y1,x1-x2) for (x1,y1),(x2,y2) in combinations(xy,2) if x1!=x2})
 directions=[(F(1),F(0))]
 directions += [(a,F(1)) for a in [roots[0]-1,roots[-1]+1,*roots,*[(a+b)/2 for a,b in zip(roots,roots[1:])]]]
 best=3*N;seen=set();cnt=0
 for a,b in directions:
  X=tuple(tuple(j for j in range(len(P)) if a*xy[j][0]+b*xy[j][1]==u)
          for u in sorted(set(a*x+b*y for x,y in xy)))
  if X in seen:continue
  seen.add(X)
  # Equal-level points may be split arbitrarily, independently of geometry.
  left=set()
  for ties in X:
   if len(left)>2*N:break
   for mask in range(1<<len(ties)):
    take=left|{v for i,v in enumerate(ties) if mask>>i&1}
    if not N<=len(take)<=2*N:continue
    seen_cross=sum(((v in take)!=(v+1 in take)) for v in range(3*N) if v%N+1<N)
    assert seen_cross>=max(0,(N+2)//3-2)
    best=min(best,seen_cross);cnt+=1
   left.update(ties)
 print(N,'old',len(P),'arcs',sum(map(len,A)),'critical order types',len(seen),'balanced tests',cnt,'min crossing',best)
if __name__=='__main__':
 for n in sys.argv[1:] or ('3','5','7','9','12'):verify(int(n))
