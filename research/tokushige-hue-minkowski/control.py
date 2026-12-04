from itertools import combinations,product
from math import gcd
def comp(n,k):
 if k==1:
  yield (n,)
 else:
  for a in range(n+1):
   for b in comp(n-a,k-1):yield (a,)+b
def proj(z):
 return (tuple(sum(z[3*i+j] for j in range(3)) for i in range(3)),
 tuple(sum(z[3*i+j] for i in range(3)) for j in range(3)),
 tuple(sum(z[3*i+j] for i in range(3) for j in range(3) if (i-j)%3==h) for h in range(3)))
def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def hull(S):
 Q=sorted(S)
 def side(S):
  h=[]
  for p in S:
   while len(h)>1 and cross(h[-2],h[-1],p)<=0:h.pop()
   h.append(p)
  return h
 return side(Q)[:-1]+side(Q[::-1])[:-1] if len(Q)>1 else Q
def root(x,y):
 g=gcd(x,y)
 return g>0 and (x//g,y//g) in {(1,1),(-1,-1),(2,-1),(-2,1),(1,-2),(-1,2)}
def check(S,n):
 H=hull(S); c=next(iter(S)); phase=(2*c[0]+c[1])%3
 for x,y,z in comp(n,3):
  if (2*x+y)%3!=phase:continue
  if len(H)==1: inside=(x,y)==H[0]
  elif len(H)==2: inside=cross(*H,(x,y))==0 and min(H)<= (x,y)<=max(H)
  else:inside=all(cross(a,b,(x,y))>=0 for a,b in zip(H,H[1:]+H[:1]))
  assert inside==((x,y) in S)
def add(A,B):return {(x+z,y+w) for (x,y),(z,w) in product(A,B)}
catalog=set(); n_fib=0
for n in range(7):
 D={}
 for z in comp(n,9):
  p,q,r=proj(z);D.setdefault((p,q),set()).add(r[:2])
 for S in D.values():
  H=hull(S); edges=list(zip(H,H[1:]+H[:1])) if len(H)>1 else []
  short=all(root(a[0]-b[0],a[1]-b[1]) for a,b in edges)
  for a,b in edges:
   if root(a[0]-b[0],a[1]-b[1]):continue
   assert len(H)>=3 and any(x==y==0 for x,y in zip((*a,n-sum(a)),(*b,n-sum(b))))
  for f in (lambda x,y:x-y,lambda x,y:x+2*y,lambda x,y:2*x+y):
   L={f(x,y) for x,y in S};assert L==set(range(min(L),max(L)+1,3));n_fib+=1
  catalog.add((n,frozenset(S),short,len(H)<=2))
pairs=0
for n,S,short,seg in catalog:
 for m,T,tshort,tseg in catalog:
  if (short and tshort) or seg or tseg:
   check(add(S,T),n+m);pairs+=1
for a,b in combinations(range(3),2):
 for c,d in combinations(range(3),2):
  D=[0]*3
  for i,j,s in ((a,c,1),(b,d,1),(a,d,-1),(b,c,-1)):D[(i-j)%3]+=s
  assert sorted(D) in [[-2,1,1],[-1,-1,2]]
print('PASS',len(catalog),'shapes;',n_fib,'primitive-normal interval probes;',pairs,'safe pair sumsets; all nine unit swap types')
