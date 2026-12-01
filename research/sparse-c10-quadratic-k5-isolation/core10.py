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

hist=Counter();wits={}
for P in part(10):
 if len(set(P))==10 or any(P[i]==P[(i+1)%10] for i in range(10)):continue
 E=sorted(set(tuple(sorted((P[i],P[(i+1)%10]))) for i in range(10)))
 for Q,F in blocks(E):
  if len(Q)<3:continue
  s=kernel(Q,F);hist[s]+=1;wits[s]=P
for s,c in sorted(hist.items(),key=str):print(s,c,wits[s])
classes=Counter()
for (r,T),c in hist.items():
    if r=='cycle':
        assert 3<=T<=8;classes['cycle']+=1;continue
    allpairs={e[:2] for e in T}; direct={e[:2] for e in T if e[2]==1}
    assert all(e[0]!=e[1] and (e[2]>1 or e[3]==1) for e in T)
    assert all(e[2]<=6 for e in T)
    if r==2:
        assert len(allpairs)==1;classes['theta']+=1
    elif r==3:
        assert len(allpairs)==3 and len(direct)>=1,(r,T);classes['triangle kernel']+=1
    elif r==4:
        assert len(direct) in (4,5,6)
        if len(direct)==4:
            miss={(i,j) for i in range(4) for j in range(i+1,4)}-direct
            assert len(miss)==2
            classes['two adjacent missing pairs' if len(set(sum((list(e) for e in miss),[])))==3 else 'two disjoint missing pairs']+=1
        else:classes[str(len(direct))+' direct branch pairs']+=1
    else:
        assert r==5 and all(e[2:]==(1,1) for e in T)
        dp=sorted(sum(i in e for e in allpairs) for i in range(5))
        assert dp in ([3,3,3,3,4],[4]*5)
        classes['wheel' if len(T)==8 else 'K5']+=1
        if len(T)==10:assert c==22
assert sum(classes.values())==51 and classes['K5']==1
print('complete 51-block dispatch',dict(sorted(classes.items())))
