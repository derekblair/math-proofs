from fractions import Fraction as F
from itertools import permutations,product
from collections import Counter
import random
A,B,T,U=map(F,('.4714','.5288','.466','.448'))
def W(*shape):
 x,y,z=sorted(shape,reverse=True)
 return x+y if z*(x+y)<=x*y else (x*y+x*z+y*z)**2/(4*x*y*z)
costs={
'weak':B+W(A+T,A,A),
'strong all high':B-T+W(2*A,2*(2*A-U),2*A-U),
'strong first low':B-T+min(B,2*A-U)+W(A+U,A,U),
}
assert all(x<F('1.998') for x in costs.values())
for k,v in costs.items():print(k,v,f'{float(v):.11f}')
for i in range(2000):
 u0,u1=U*i/2000,U*(i+1)/2000
 f=lambda v:min(B,2*A-v)+W(A+v,A,v)
 assert f(u0)<=f(u1)

# Validate exact weighted dispatch with original supports, deterministic greedy
# hit ownership and the two contraction domain restrictions, not just a final sum equality.
R=random.Random(6474); route=Counter()
pairs=list((i,j) for i in range(5) for j in range(i+1,5))
def edge(a,b):return (a,b) if a<b else (b,a)
def test(N,E,t,u,roles=None):
 if roles is None:roles=[set(range(N)) for _ in range(5)]
 ns={v:set(w for w in range(N) if edge(v,w) in E) for v in range(N)}
 cv={e: ns[e[0]]&ns[e[1]] for e in E}
 STRONG={e for e in E if len(cv[e])>=t}
 rem=set(STRONG);owners={}
 while rem:
  p=min(range(N),key=lambda v:(-sum(v in cv[e] for e in rem),v))
  caught={e for e in rem if p in cv[e]};assert caught
  for e in caught:owners[e]=p
  rem-=caught
 expect=Counter();got=Counter()
 for X in permutations(range(N),5):
  if any(x not in roles[i] for i,x in enumerate(X)):continue
  es=[edge(X[i],X[j]) for i,j in pairs]
  if not all(e in E for e in es):continue
  z=1
  for e in es:z*=E[e]
  h=next((h for h,e in enumerate(es) if e in STRONG),None)
  if h is None:
   expect['weak',X[0]]+=z
  else:
   p=owners[es[h]];a,b=pairs[h];S=ns[p]
   low=next((i for i in range(5) if i not in (a,b) and len(ns[X[i]]&S)<u),None)
   expect['strong',h,p,low]+=z
 for v in roles[0]:
  dom=ns[v]
  for X in permutations(dom,4):
   if any(x not in roles[i+1] for i,x in enumerate(X)):continue
   ed=[edge(v,x) for x in X]
   ed += [edge(X[i],X[j]) for i in range(4) for j in range(i+1,4)]
   if not all(e in E and e not in STRONG for e in ed):continue
   z=1
   for e in ed:z*=E[e]
   got['weak',v]+=z
 for h,(a,b) in enumerate(pairs):
  outside=[i for i in range(5) if i not in (a,b)]
  for p in sorted(set(owners.values())):
   S=ns[p]
   HI={v for v in range(N) if len(ns[v]&S)>=u};LO=set(range(N))-HI
   P={(x,y) for x,y in product(S,repeat=2) if owners.get(edge(x,y))==p}
   for low in [None]+outside:
    ds={i:(HI if low is None or i<low else LO if i==low else range(N)) for i in outside}
    for x,y in P:
     if x not in roles[a] or y not in roles[b]:continue
     for vals in product(*(set(ds[i])&roles[i] for i in outside)):
      X=dict(zip([a,b]+outside,(x,y)+vals))
      es=[edge(X[i],X[j]) for i,j in pairs]
      if not all(e in E for e in es) or any(e in STRONG for e in es[:h]):continue
      if low is not None:
       v=X[low]
       assert x in ns[v]&S and y in ns[v]&S
       assert all(X[i] in ns[v] for i in outside if i!=low)
      z=1
      for e in es:z*=E[e]
      got['strong',h,p,low]+=z
      route['all high' if low is None else 'first low']+=1
 assert {k:v for k,v in got.items() if v}=={k:v for k,v in expect.items() if v}
 if any(k[0]=='weak' and v for k,v in expect.items()):route['weak host']+=1

for r in range(180):
 n=5+r%3;prob=[.45,.65,.78,1.][r%4]
 E={(a,b):R.choice((-3,-2,-1,0,1,2,3)) for a in range(n) for b in range(a+1,n) if R.random()<prob}
 test(n,E,1+(r//7)%n,1+(r//3)%n)
assert all(route[k]>0 for k in ('weak host','all high','first low'))
for r in range(45):
 n=5+r%3;prob=[.55,.75,1.][r%3]
 E={(a,b):R.choice((-3,-2,-1,0,1,2,3)) for a in range(n) for b in range(a+1,n) if R.random()<prob}
 roles=[{v for v in range(n) if R.random()<.73} for _ in range(5)]
 mask=set.union(*roles);E={e:w for e,w in E.items() if all(v in mask for v in e)}
 test(n,E,1+(r//7)%n,1+(r//3)%n,roles)
print('225 signed hosts, including 45 tagged-domain profiles; route coverage',dict(route))
