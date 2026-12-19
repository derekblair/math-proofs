from itertools import permutations
from collections import Counter
def cover(p,S):
 n=len(p);I={p[i] for i in S}
 cuts=[]
 for T in (S,I):
  C=set();k=0
  while k<n:
   if k not in T:k+=1;continue
   if k+1 not in T:return False
   C.add(k);k+=2
  cuts.append(C)
 F=list(range(2*n))
 def find(i):
  while F[i]!=i:i=F[i]
  return i
 def edge(i,j):
  u,v=find(i),find(j)
  if u==v:return False
  F[u]=v;return True
 for a in range(2):
  for i in range(n-1):
   if i not in cuts[a] and not edge(a*n+i,a*n+i+1):return False
 for i in S:
  if not edge(i,n+p[i]):return False
 return find(0)!=find(n)
def masks(n,i=0,S=()):
 if i>=n:
  yield frozenset(S);return
 yield from masks(n,i+1,S)
 if i+1<n:yield from masks(n,i+2,S+(i,i+1))
checks=0
for n in range(9,21):
 for c in range(1,n,2):
  for x in range(c+3,n,2):
   for y in range(x+4,n,2):
    d=x+1;p=list(range(n));p[c],p[d]=d,c;p[x],p[y]=y,x
    X={c,c+1}|set(range(x,y));C=set(range(c,x+1))|{y-1,y}
    expected={frozenset(T) for T in [X,C,{p[i] for i in X},{p[i] for i in C}]}
    got={S for S in masks(n) if S and cover(p,S)}
    assert expected==got,(n,c,x,y,expected,got)
    checks+=1
print('all',checks,'general sparse two-swap placements through length20')
