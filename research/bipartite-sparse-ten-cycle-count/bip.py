from itertools import permutations
from collections import defaultdict,Counter

def part(n,a=[0]):
 if len(a)==n:
  yield tuple(a);return
 for i in range(max(a)+2):
  yield from part(n,a+[i])

def blocks(E):
 V=set(x for e in E for x in e)
 for u in V:
  todo=V-{u};C=[]
  while todo:
   seen={todo.pop()}
   while 1:
    step={y for x,y in (*E,*[(b,a) for a,b in E]) if x in seen and y in todo}
    if not step:break
    seen|=step;todo-=step
   C.append(seen)
  if len(C)>1:
   for c in C:
    c=c|{u}
    yield from blocks([e for e in E if set(e)<=c])
   return
 yield V,E

def kernel(Q,E):
 adj={u:{x for a,b in E for v,x in [(a,b),(b,a)] if v==u} for u in Q}
 T={u for u in Q if len(adj[u])>=3}
 if not T:return ('cycle',len(E))
 Ed=Counter()
 for u in T:
  for v in adj[u]:
   x,y=u,v; L=1
   while y not in T:
    x,y=y,next(iter(adj[y]-{x}));L+=1
   Ed[min(u,y),max(u,y),L]+=1
 F={e:q//2 for e,q in Ed.items()}
 assert all(q%2==0 for q in Ed.values())
 B=min(tuple(sorted((min(p[u],p[v]),max(p[u],p[v]),r,q)
          for (u,v,r),q in F.items())) for perm in permutations(range(len(T))) for p in [dict(zip(T,perm))])
 return len(T),B

ps=list(part(5)); hist=Counter();wits={}
for even in ps:
 for odd in ps:
  P=[z for q0,q1 in zip(even,odd) for z in (q0,5+q1)]
  if len(set(P))==10:continue
  E=sorted(set(tuple(sorted((P[i],P[(i+1)%10]))) for i in range(10)))
  for Q,F in blocks(E):
   if len(Q)<3:continue
   s=kernel(Q,F);hist[s]+=1;wits[s]=P
for s,c in sorted(hist.items(),key=str):print(s,c,wits[s])
