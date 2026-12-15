from ast import literal_eval
from collections import Counter,defaultdict
from itertools import combinations
exec(open('bases.py').read().split('P=readP();')[0])
P=readP()
sq=[(v,i,j) for v in range(128) for i,j in combinations(range(7),2) if not v&(1<<i|1<<j)]
si={s:i for i,s in enumerate(sq)}
cu=[(v,i,j,k) for v in range(128) for i,j,k in combinations(range(7),3) if not v&(1<<i|1<<j|1<<k)]
ci={s:i for i,s in enumerate(cu)}
def sv(s):
 v,i,j=s
 return sum(1<<(1120+u) for u in (v,v^(1<<i),v^(1<<j),v^(1<<i|1<<j)))|sum(1<<ci[v&~(1<<k),*sorted([i,j,k])] for k in range(7) if k not in (i,j))
M=[sv(s) for s in sq]
balls=[sum(1<<y for y in [x]+[x^(1<<j) for j in range(7)]) for x in range(128)]
def rhs(mark,C):
 L,H=P[mark];W=0
 for u in L+H:W^=1<<u
 for u,v in C:W^=(1<<u)|(1<<v)
 for u in L:W^=balls[u]
 return W<<1120
def solve(D,target,t):
 piv={}; free=[]
 for i,e in enumerate(D):
  x=M[e];w=1<<i
  while x:
   p=x.bit_length()-1
   if p in piv:
    b,c=piv[p];x^=b;w^=c
   else:piv[p]=(x,w);break
  else:free.append(w)
 basis=[(1<<p,*piv[p]) for p in sorted(piv,reverse=True)]
 def mod(x):
  w=0
  for p,v,c in basis:
   if x&p:x^=v;w^=c
  return x,w
 R,base=mod(target)
 S=[]
 if not t:
  if R:return []
  S=[([],base)]
 else:
  assert t<=3
  DD=set(D); rem=[];index=defaultdict(list)
  for i,s in enumerate(M):
   if i in DD:continue
   x,w=mod(s)
   if t==1:
    if x==R:S.append(([i],base^w))
   else:
    rem.append((i,x,w));index[x].append((i,w))
  if t==2:
   for i,x,w in rem:
    for j,u in index.get(x^R,()):
     if j>i:S.append(([i,j],base^w^u))
  if t==3:
   for a,(i,x,w) in enumerate(rem):
    p=x^R
    for j,y,v in rem[a+1:]:
     for k,u in index.get(p^y,()):
      if k>j:S.append(([i,j,k],base^w^v^u))
 basisSol=[0]
 for f in free:basisSol+=[x^f for x in basisSol]
 out=[]
 for Es,b in S:
  for f in basisSol:
   z=f^b; F=Es+[D[i] for i in range(len(D)) if z>>i&1]
   t0=0
   for k in F:t0^=M[k]
   assert t0==target
   out.append(sorted(sq[i] for i in F))
 return out
