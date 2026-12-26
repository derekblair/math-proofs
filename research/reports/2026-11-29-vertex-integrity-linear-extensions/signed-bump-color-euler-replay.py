from itertools import product
from functools import cache

def cond(c,a,b):
 L=sum(c)
 if L==0:return False
 if L==1:return a==b and c[a]==1
 e=[(i==a)+(i==b) for i in range(len(c))]
 return all(e[i]<=c[i] and c[i]<=L-c[i]-1+e[i] for i in range(len(c)))

def literal(c,a,b):
 if c[a]==0:return False
 c=list(c);c[a]-=1
 @cache
 def dp(c,p):
  if sum(c)==0:return p==b
  return any(dp(c[:i]+(c[i]-1,)+c[i+1:],i) for i,x in enumerate(c) if x and i!=p)
 return dp(tuple(c),a)

def make(c,a,b):
 n=len(c);L=sum(c)
 if L==1:return (a,)
 e=[(i==a)+(i==b) for i in range(n)]
 d=[2*x-y for x,y in zip(c,e)];edges=[]
 while max(d)>0:
  x,y=sorted(range(n),key=lambda i:-d[i])[:2]
  assert d[y]>0
  d[x]-=1;d[y]-=1;edges.append((x,y))
 def component(seed,omit=-1):
  S={seed}
  while True:
   T=S|{z for id,(x,y) in enumerate(edges) if id!=omit for u,z in ((x,y),(y,x)) if u in S}
   if S==T:return T
   S=T
 while True:
  U=component(a)
  other=next((i for i in range(n) if c[i] and i not in U),None)
  if other is None:break
  V=component(other)
  i=next(i for i,(x,y) in enumerate(edges) if x in U)
  j=next(j for j,(x,y) in enumerate(edges) if x in V)
  x,y=edges[i];u,v=edges[j]
  assert len(component(u,omit=j))==len(V)
  edges[i]=(x,u);edges[j]=(y,v)
 stack=[a];word=[]
 while stack:
  x=stack[-1]
  i=next((i for i,(u,v) in enumerate(edges) if u==x or v==x),None)
  if i is None:word.append(stack.pop())
  else:
   u,v=edges.pop(i)
   stack.append(v if x==u else u)
 return tuple(reversed(word))

trials=feasible=0
for n in range(1,6):
 for c in product(range(4),repeat=n):
  for a,b in product(range(n),repeat=2):
   f=cond(c,a,b);assert f==literal(c,a,b),(c,a,b,f)
   trials+=1
   if f:
    w=make(c,a,b);feasible+=1
    assert w[0]==a and w[-1]==b and all(x!=y for x,y in zip(w,w[1:])) and tuple(w.count(i) for i in range(n))==c
print(trials,'fixed-end cases,',feasible,'constructive Euler witnesses verified')
