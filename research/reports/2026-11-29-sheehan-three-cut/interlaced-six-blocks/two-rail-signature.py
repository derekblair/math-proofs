from itertools import permutations
from collections import Counter
def signature(p):
 m=len(p);stat=[0,0,0];P={0:0,m-1:1,m:2,2*m-1:3}
 def run(S):
  D=set();i=0
  while i<m:
   if S>>i&1:
    if i==m-1 or not S>>(i+1)&1:return None
    D.add(i);i+=2
   else:i+=1
  return D
 for S in range(1<<m):
  A=run(S)
  if A is None:continue
  B=run(sum(1<<p[i] for i in range(m) if S>>i&1))
  if B is None:continue
  V=list(range(2*m))
  def root(i):
   while V[i]!=i:i=V[i]
   return i
  def link(a,b):
   a,b=root(a),root(b)
   V[a]=b;return a!=b
  for i in range(m-1):
   if i not in A:link(i,i+1)
   if i not in B:link(i+m,i+m+1)
  if not all(link(i,p[i]+m) for i in range(m) if S>>i&1):continue
  mate=next(j for j in P if j and root(j)==root(0))
  stat[P[mate]-1]+=1
 return tuple(stat)
if __name__=='__main__':
 for m in range(2,8):
  allp=Counter();examples={}
  for p in permutations(range(m)):
   s=signature(p);r=tuple(x%2 for x in s)
   allp[r]+=1;examples.setdefault(r,(p,s))
  print(m, sorted(allp.items()));print('odd examples', {r:p for r,p in examples.items() if sum(r)%2})

def oscillating(m):
 return (1,)+tuple(i+2 if i%2 else i-2 for i in range(1,m-1))+(m-2,)

def complement_cover_brute(p):
 """Enumerate complement perfect matchings directly (no active runs)."""
 n=len(p);V=set(range(2*n));T={0,n-1,n,2*n-1}
 A={x:set() for x in V}
 def add(x,y):A[x].add(y);A[y].add(x)
 for i in range(n-1):add(i,i+1);add(n+i,n+i+1)
 for i,j in enumerate(p):add(i,n+j)
 def match(W):
  if not W:
   yield frozenset()
   return
  x=min(W,key=lambda y:(len(W&A[y]),y))
  for y in W&A[x]:
   for E in match(W-{x,y}):yield E|{frozenset((x,y))}
 def get_cover(M):
  P={};U=V.copy()
  while U:
   s=min(U);Q=[s];U.remove(s)
   for x in Q:
    for y in A[x]&U:
     if frozenset((x,y)) not in M:Q.append(y);U.remove(y)
   terms=T&set(Q)
   if len(terms)!=2:return None
   l,r=sorted(terms);P[l]=r
  return P[0]
 C=Counter()
 for M in match(V):
  t=get_cover(M)
  if t is not None:
   rung=sum(frozenset((i,n+j)) not in M for i,j in enumerate(p))
   C[t,rung]+=1
 return C

if __name__=='__main__':
 for m in range(2,21,2):
  p=oscillating(m)
  assert sorted(p)==list(range(m))
  assert all(p[m-1-i]==m-1-p[i] for i in range(m))
  assert complement_cover_brute(p)==Counter({(m-1,0):1,((m-1 if m%4==0 else 2*m-1),m):1})
  print('oscillating m',m,'only empty and full switch, by direct complement perfect matchings')
