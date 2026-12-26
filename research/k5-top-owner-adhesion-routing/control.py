from itertools import product,combinations
from collections import Counter
from random import Random
rng=Random(4511658)
pairs=list(combinations(range(5),2))
def fixture(case):
 V=[[],[],[],[]]
 def new(i):
  v=(i,len(V[i]));V[i].append(v);return v
 bags=[];par=[];ownerE={}
 def bag(xs,up):
  bags.append(set(xs));par.append(up);return len(bags)-1
 kind=case%3;k=2+case%3
 if kind==0:
  shared=[new(0),new(0)]
  mains=[]
  for i in range(k):
   idx=bag(shared+[new(1),new(2),new(3)],None if i==0 else 0)
   mains.append(idx);ownerE[idx]=i+1
  for i in mains:
   for v in sorted(bags[i]-set(shared)):
    w=shared[0]
    bag([v,w]+[new(r) for r in range(4) if r not in (v[0],w[0])],i)
  # All newly introduced vertices shared with children, but owner still first bag.
  for r in range(4):
   for v in V[r]:
    inds=[i for i,S in enumerate(bags) if v in S]
    if len(inds)==1:bag([v],inds[0])
 elif kind==1:
  seq=[new(i%4) for i in range(k+4)]
  for i in range(k+1):ownerE[bag(seq[i:i+4],None if i==0 else i-1)]=i+1
 else:
  shared=[new(i) for i in range(3)]
  for i in range(k):
   idx=bag(shared+[new(3),new(3)],None if i==0 else 0);ownerE[idx]=i+1
 def val():return 1 if case==0 else rng.randrange(-2,3)
 W={tuple(sorted((a,b))):val() for S in bags for a,b in combinations(sorted(S),2) if a[0]!=b[0]}
 E=[(4,j) for j in range(max(ownerE.values())+1)]
 for g,ee in enumerate(E):
  if g==0:S=set().union(*bags)
  else:S=set().union(*(bags[i] for i,o in ownerE.items() if o==g))
  for v in S:W[v,ee]=val()
 U={v:val() for l in V+[E] for v in l}
 return V+[E],bags,par,W,U
def prod(x,W,U):
 z=1
 for i,j in pairs:z*=W.get((x[i],x[j]),0)
 for v in x:z*=U[v]
 return z
def verify(data):
 V,B,p,W,U=data;J=len(B);stat=Counter()
 member={v:[i for i,S in enumerate(B) if v in S] for r in V[:4] for v in r}
 top={v:x[0] for v,x in member.items()}
 assert all(sum(p[i] in x for i in x)==len(x)-1 for v,x in member.items())
 S=[(bb&B[p[i]]) if p[i] is not None else set() for i,bb in enumerate(B)]
 assert all(len(x)<=3 for x in S)
 assert all(B[i]-S[i]=={v for v in B[i] if top[v]==i} for i in range(J))
 depth=[0];depth.extend([0]*(J-1))
 for i in range(1,J):depth[i]=depth[p[i]]+1
 C=[{} for i in B];F=[{} for i in B];E=[set() for i in B]
 for (u,v),z in W.items():
  if v[0]==4:
   t=top[u];F[t][u,v]=z;E[t].add(v);stat['routedE']+=1
  else:
   i=max([top[u],top[v]],key=lambda j:depth[j]);assert u in B[i] and v in B[i]
   C[i][u,v]=z
 for i in range(J):
  for u,v in combinations(sorted(S[i]),2):
   if (u,v) in W:assert (u,v) not in C[i];C[i][u,v]=W[u,v];stat['coreCopies']+=1
  assert C[i]=={(u,v):z for (u,v),z in W.items() if u in B[i] and v in B[i]}
  for e,v in product(E[i],S[i]):
   stat['separatorProbes']+=1
   if (v,e) in W: F[i][v,e]=W[v,e]
  assert F[i]=={(u,v):z for (u,v),z in W.items() if u in B[i] and v in E[i]}
  stat['productiveBags']+=int(bool(E[i]))
  stat['oldFullECopies']+=sum(u in B[i] and v[0]==4 for u,v in W)
  stat['newECopies']+=len(F[i])
 assert stat['separatorProbes']<=3*stat['routedE']
 assert stat['productiveBags']<=stat['routedE']
 full=0
 for x in product(*V):
  if all((x[i],x[j]) in W for i,j in pairs):
   own=[i for i,b in enumerate(B) if set(x[:4])<=b];assert len(own)==1 and x[4] in E[own[0]]
  full+=prod(x,W,U)
 local=0
 for i in range(J):
  D=[[u for u in sorted(B[i]) if u[0]==r] for r in range(4)]+[sorted(E[i])]
  O=[(0,1,2,3,4),(0,2,1,3,4),(0,3,1,2,4)][i%3]
  K=C[i]|F[i]
  for y in product(*(D[r] for r in O)):
   x=[None]*5
   for j,v in zip(O,y):x[j]=v
   local+=prod(x,K,U)
 if all(len(a)>1 for a in member.values()):
  assert all(not any(len(member[v])==1 for v in b) for b in B)
  stat['noPrivateFixtures']+=1
  b=B[0];assert any(all((x[i],x[j]) in W for i,j in combinations(range(4),2))
     for x in product(*[[v for v in sorted(b) if v[0]==r] for r in range(4)]))
  stat['rootBoundaryK4']+=1
 assert full==local
 return stat
Z=Counter()
for case in range(18):Z.update(verify(fixture(case)))
assert Z['oldFullECopies']>Z['newECopies'] and Z['noPrivateFixtures']==6
print(dict(fixtures=18,**Z))
