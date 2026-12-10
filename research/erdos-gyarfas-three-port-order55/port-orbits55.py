from itertools import combinations, product
from collections import deque
Q=list(range(6)); A=list(range(6,12))
B=[[12],[13,14],[15,16],[17],[18,19],[20,21]]
board=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]

def core(l,r):
 E={tuple(sorted(e)) for e in [*((i,(i+1)%6) for i in Q),*((i,A[i]) for i in Q),(A[0],A[3]),*((A[i],b) for i in Q for b in B[i]),*list(zip(B[1],B[2]))[:l],*list(zip(B[4],B[5]))[:r]]}
 plus=set(Q[::2]+A[1::2]+[b for i in Q if i%2==0 for b in B[i]])
 L={}; k=22
 for i in Q[1::2]:
  for b in B[i]:
   n=3-sum(b in edge for edge in E)
   L[b]=list(range(k,k+n));k+=n
 P=list(range(22,k));ext=list(range(k,k+17-len(P))); plus.update(P+ext)
 E.update(tuple(sorted((s,c))) for s,n in L.items() for c in n)
 return E,plus,L,P,ext
def reflect(l,r):
 E,plus,L,P,ext=core(l,r); E2,plus2,L2,P2,ext2=core(r,l)
 p=list(range(ext[-1]+1))
 for i in Q:
  j=(-i)%6;p[i]=j;p[A[i]]=A[j]
  for a,b in zip(B[i],B[j]):p[a]=b
 for b,K in L.items():
  assert len(K)==len(L2[p[b]])
  for a,z in zip(K,L2[p[b]]):p[a]=z
 assert sorted(p)==list(range(len(p)))
 assert {p[x] for x in plus}==plus2
 assert {tuple(sorted((p[x],p[y]))) for x,y in E}==E2
 return p
for l,r in board:
 E,plus,L,P,ext=core(l,r);S=[b for i in Q[::2] for b in B[i]]
 reflection=reflect(l,r)
 N=ext[-1]+1;G=([reflection] if l==r else [])
 def swap(p, x,y):p[x],p[y]=y,x
 def lift(p):
  for b,K in L.items():
   assert len(K)==len(L[p[b]])
   for a,z in zip(K,L[p[b]]):p[a]=z
  return p
 for i,j,s in [(1,2,l),(4,5,r)]:
  if s==0:
   for u in (i,j):
    p=list(range(N));swap(p,*B[u]);G.append(lift(p))
  elif s==2:
   p=list(range(N));swap(p,*B[i]);swap(p,*B[j]);G.append(lift(p))
 for n in L.values():
  if len(n)==2:
   p=list(range(N));swap(p,*n);G.append(p)
 for p in G:
  assert sorted(p)==list(range(N))
  assert {p[x] for x in plus}==plus
  assert {tuple(sorted((p[x],p[y]))) for x,y in E}==E
 for t in range(4):
  X=[(s,p) for s in combinations(S,t) for p in combinations(P+ext,3-t)
     if [x for x in p if x in ext]==ext[:sum(x in ext for x in p)]]
  D={z:i for i,z in enumerate(X)};seen=set();J=[]
  for z in X:
   if z in seen:continue
   J.append(D[z]);stack=deque([z]);seen.add(z)
   while stack:
    s,p=stack.popleft()
    for q in G:
     nxt=tuple(sorted(q[x] for x in s)),tuple(sorted(q[x] for x in p))
     assert nxt in D
     if nxt not in seen:seen.add(nxt);stack.append(nxt)
  assert len(seen)==len(X)
  print(l,r,t,len(X),len(J),*J)
