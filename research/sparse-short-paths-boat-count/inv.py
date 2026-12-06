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
P={}
for k in range(2,11):
 P[k],W=get(k)
 print('path vertices',k,'nontrivial support types',len(P[k]))
 assert k==2 or set(P[k-1])<=set(P[k])
 if k==10:W10=W
C,_=get(10,True);P=P[10]
assert len(P)==58 and len(set(P)-set(C))==16
print('all types with occurrence counts and a witness')
for T,count in sorted(P.items(),key=str):print(T,count,W10[T],'new' if T not in C else 'old')
tri=[];thetas=[];hist=Counter()
for n,s in P:
 if n=='cycle':
  assert 3<=s<=9;hist['cycle']+=1;continue
 allpairs=set((a,b) for a in range(n) for b in range(a+1,n))
 D={j[:2] for j in s if j[2]==1}
 assert all((q==1 or l>1) and 1<=l<=6 for a,b,l,q in s)
 def lengths(pair):return sorted(l for a,b,l,q in s if (a,b)==pair and l>1 for _ in range(q))
 if n==2:
  thetas.append(sorted(l for a,b,l,q in s for _ in range(q)));hist['theta orig']+=1
 elif n==3:
  M=allpairs-D
  if len(D)==1:
   assert sorted(lengths(p) for p in M) in ([[2],[2,2]],[[2,2],[2,2]])
   hist['tri one-direct']+=1
  elif len(D)==2:
   L=sorted([2]+lengths(next(iter(M))))
   assert len(L)>=2
   if len(L)>=3:thetas.append(L)
   else:assert sum(L)<=9
   hist['tri two-direct']+=1
  else:
   assert len(D)==3
   hist['tri three-direct']+=1
 elif n==4:
  M=allpairs-D
  if len(D)==6:hist['four six-direct']+=1
  elif len(D)==5:
   assert lengths(next(iter(M))) in ([],[2],[3],[2,2])
   hist['four five-direct']+=1
  else:
   assert len(D)==4
   if len(set(sum((list(p) for p in M),[])))==4:
    assert sorted(lengths(p) for p in M) in ([[],[]],[[2],[2]])
    hist['four disjoint missing']+=1
   else:
    assert sorted(lengths(p) for p in M)==[[2],[2]]
    hist['four adjacent missing']+=1
 else:
  assert n==5 and all(l==q==1 for a,b,l,q in s)
  ds=sorted(sum(i in e for e in D) for i in range(n))
  assert ds in ([3,3,3,3,4],[3,3,4,4,4])
  hist['wheel' if len(D)==8 else 'K5-minus-edge']+=1
assert sum(hist.values())==58
print('dispatch census',dict(sorted(hist.items())))
assert all(len(L)>=3 and sum(L)<=9 for L in thetas)
no=sorted(set(tuple(L) for L in thetas if 1 not in L),key=str)
for L in no:
 assert max(L)<=5 and (L[0]==2 or L==(3,3,3))
 if L!=(3,3,3) and sum(l>=3 for l in L)==2:
  assert tuple(l for l in L if l>=3) in ((3,3),(3,4))
print('complete no-direct theta designs (original or folded):',no)
