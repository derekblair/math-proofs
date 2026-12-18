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

def get(k,cycle=False):
 h=Counter();w={}
 for p in part(k):
  ne=k-1+cycle
  if any(p[i]==p[(i+1)%k] for i in range(ne)):continue
  E=sorted(set(tuple(sorted((p[i],p[(i+1)%k]))) for i in range(ne)))
  for Q,F in blocks(E):
   if len(Q)<3:continue
   x=kernel(Q,F);h[x]+=1;w[x]=p
 return h,w
H,W=get(11)
assert len(H)==132
P=Counter()
for (n,s),occ in sorted(H.items(),key=str):
 if n!=4:continue
 D={(u,v) for u,v,l,c in s if l==1}
 if len(D)!=3:continue
 ext=[(a,b,l,c) for a,b,l,c in s if (a,b) in D and l>1]
 assert max((x[2] for x in ext),default=0)<=3
 miss=[(a,b,l,c) for a,b,l,c in s if (a,b) not in D]
 assert all(l==2 for a,b,l,c in miss)
 deg=tuple(sorted(sum(i in d for d in D) for i in range(4)))
 if deg==(1,1,2,2):
  if len(miss)==1:
   a,b,l,c=miss[0]
   assert c in (1,2)
   assert all(sum(i in e for e in D)==1 for i in (a,b))
   kind='path-endpoint-'+str(c)
  else:
   assert len(miss)==3 and all(c==1 for a,b,l,c in miss)
   kind='path-full'
 else:
  assert deg in ((0,2,2,2),(1,1,1,3))
  assert len(miss)==3 and all(c==1 for a,b,l,c in miss)
  kind='triangle' if deg==(0,2,2,2) else 'star'
 P[kind]+=1
 print(kind,'occurrences',occ,'kernel',s,'witness',W[n,s])
assert dict(P)==dict.fromkeys(('path-endpoint-1','path-endpoint-2','path-full','star','triangle'),1)
print('complete support obligations',dict(sorted(P.items())))
