from itertools import product
from collections import Counter
e=lambda a,b:tuple(sorted((a,b)))
E={}
for i in range(5):
 for a,b in ((i,(i+2)%5),(i,5+i),(5+i,10+i),(10+i,5+(i+1)%5),(10+i,15+i)):
  E[e(a,b)]=0
 E[e(15+i,15+(i+1)%5)]=1<<i
A=[{v if u==i else u for u,v in E if i in (u,v)} for i in range(20)]
W=set()
for a in range(20):
 def dfs(path,k,m):
  x=path[-1]
  if len(path)>=3 and a in A[x] and path[1]<x:
   j=E[e(a,x)]
   W.add((m|j,k+(j==0)))
  for y in A[x]:
   if y<=a or y in path:continue
   j=E[e(x,y)]
   dfs((*path,y),k+(j==0),m|j)
 dfs((a,),0,0)
print('two collar profiles',len(W))
assert len(W)==294
def p(x):return x>=4 and not x&(x-1)
def hit(u):return any(p(k+sum(u[i] for i in range(5) if m>>i&1)) for m,k in W)
def can(x):return min(w[i:]+w[:i] for i in range(5) for w in (x,x[::-1]))
for h in (16,17):
 bad=[]
 for t in product(range(15,h+1),repeat=5):
  if any(t[i]+t[i-1]<31 for i in range(5)):continue
  if not hit(tuple(x-2 for x in t)):bad.append(t)
 print(h,len(bad),sorted(set(map(can,bad))))
 assert (len(bad),set(map(can,bad)))==({16:(0,set()),17:(10,{(16,16,17,17,17),(16,17,16,17,17)})}[h])
