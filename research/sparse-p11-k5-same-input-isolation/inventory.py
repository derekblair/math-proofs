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
from math import factorial,prod
H,V=get(11);hist=Counter()
assert len(H)==132
def near_shapes():
 return {
 (((0,1),(0,2),(0,3),(1,2),(1,4),(2,3),(2,4),(3,4)),()):'parallel-fold-wheel',
 (((0,1),(0,2),(0,3),(1,4),(2,3),(2,4),(3,4)),()):'parallel-fold-suppress',
 (((0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3)),((2,4),)):'universal-near-clique-A',
 (((0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,4),(3,4)),((1,4),)):'universal-near-clique-B',
 (((0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,4)),((3,4),)):'universal-rim-wheel',
 (((0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,4)),((0,4),)):'spoke-wheel',
 }
def theta(P):
 assert len(P)>=3 and sum(P)<=10 and max(P)<=7
 if 1 in P:assert P.count(1)==1;return 'theta-direct'
 if P in ([3,3,3],[3,3,4]):return 'theta-special'
 assert P[0]==2 and max(P)<=6
 H=[x for x in P if x>2]
 assert len(H)<=2 and sum(H)<=8
 return 'theta-equality'
for (n,K),num in sorted(H.items(),key=str):
 if n=='cycle':
  assert 3<=K<=10;k='cycle'
 else:
  D={(a,b) for a,b,l,q in K if l==1}
  assert all(1<=l<=7 and (l>1 or q==1) for a,b,l,q in K)
  M={(a,b):tuple(l for aa,bb,l,q in K if (a,b)==(aa,bb) and l>1 for _ in range(q))
     for a in range(n) for b in range(a+1,n) if (a,b) not in D}
  s=tuple(sorted(x for x in M.values()))
  if n==2:
   k=theta(sorted(l for a,b,l,q in K for _ in range(q)))
  elif n==3:
   assert all(s)
   if len(D)==0:
    assert s==((2,),(2,2),(2,2));k='three-subdivided'
   elif len(D)==1:
    assert s in (((2,2),(2,2)),((2,),(2,2)),((2,2),(2,3)),((2,2),(3,)),((2,),(2,3)))
    k='three-direct-one-long' if any(3 in p for p in s) else 'three-direct-one-short'
   elif len(D)==2:
    P=sorted((2,)+s[0])
    if len(P)==2:assert sum(P)<=6;k='three-direct-two-cycle'
    else:k='three-direct-two-'+theta(P)
   else:
    assert len(D)==3;k='three-direct-three'
  elif n==4:
   if len(D)==3:
    ds=sorted(sum(i in e for e in D) for i in range(4))
    if ds==[1,1,2,2] and sum(bool(x) for x in s)==1:
     assert s in (((),(),(2,)),((),(),(2,2)))
     uv=next(p for p in M if M[p])
     assert all(sum(i in e for e in D)==1 for i in uv)
    else:
     assert ds in ([1,1,2,2],[1,1,1,3],[0,2,2,2])
     assert s==((2,),(2,),(2,))
    k='four-direct-three'
   elif len(D)==4:
    assert s in (((),()),((),(2,)),((),(2,2)),((2,),(2,)),((2,),(3,)),((2,),(2,2)))
    adjacent=len(set(x for e in M for x in e))==3
    assert not adjacent or any(s)
    k='four-direct-four-adjacent' if adjacent else 'four-direct-four-disjoint'
   elif len(D)==5:
    assert s in (((),),((2,),),((3,),),((4,),),((2,2),),((2,3),))
    k='four-direct-five'
   else:
    assert len(D)==6;k='four-direct-six'
  else:
   assert n==5
   val=(tuple(sorted(D)),tuple(p for p in M if M[p]))
   if val in near_shapes():
    k=near_shapes()[val]
    if val[1]:assert all(M[p]==(2,) for p in val[1])
    else:assert len(K)==len(D)+1
   else:
    ds=sorted(sum(i in e for e in D) for i in range(5))
    assert len(K)==len(D) and not any(s)
    assert ds in ([3,3,3,3,4],[3,3,4,4,4],[4]*5)
    k={8:'wheel',9:'near-clique',10:'EXTRACT-K5'}[len(D)]
 hist[k]+=1
 print(k,(n,K),num,V[n,K])
print('total support dispatch',dict(sorted(hist.items())))
assert sum(hist.values())==132 and hist['EXTRACT-K5']==1

mu=0;c=0
for a in part(11):
 if len(set(a))!=5:continue
 E=set(tuple(sorted((x,y))) for x,y in zip(a,a[1:]))
 if any(x==y for x,y in E) or len(E)!=10:continue
 assert a[0]==a[-1]
 assert sorted(Counter(a).values())==[2,2,2,2,3]
 c+=1
 mu+=prod((-1)**(v-1)*factorial(v-1) for v in Counter(a).values())
assert c==22 and mu==44 and mu*120//2==2640
print('P11 K5-occurrence partitions, summed labeled coefficient, ordinary multiplier:',c,mu,mu*120//2)
