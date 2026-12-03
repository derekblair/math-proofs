from itertools import product,permutations,combinations
from pathlib import Path
from math import gcd
import json
r=5
E0=[(a,a^(1<<j))for a in range(8)for j in range(3)if a<a^(1<<j)]
T={(0,1),(0,2),(0,4),(1,3),(1,5),(2,6),(3,7)}
k=0;E={}
for a,b in E0:
   u=tuple(int((a,b)not in T and j==k)for j in range(r))
   if (a,b)not in T:k+=1
   E[a,b]=u;E[b,a]=tuple(-x for x in u)
assert k==r
def differences(paths,projection=lambda x:x):
 B={0:(paths[0][0],projection((0,)*r))};used={B[0]}
 for (a,b),P in zip(combinations(range(4),2),paths):
  p,v=B[a];assert P[0]==p;W=[]
  for x,y in zip(P,P[1:]):
   v=projection(tuple(a+b for a,b in zip(v,E[x,y])));W.append((y,v))
  if b in B:assert B[b]==W[-1]
  else:
   assert W[-1]not in used;B[b]=W[-1];used.add(W[-1])
  J=set(W[:-1]);assert len(J)==len(P)-2 and not J&used;used.update(J)
 return {tuple(a-b for a,b in zip(v,w))for (x,v),(y,w)in combinations(used,2)if x==y}
def prim(v):
 n=gcd(*v)
 if not n:return None
 if next(x for x in v if x)<0:n=-n
 return tuple(x//n for x in v)
P=list(combinations(range(r),2));Q=list(combinations(range(r),3));index={v:i for i,v in enumerate(P)}
Q0=[(i,j,k,index[j,k],index[i,k],index[i,j])for i,j,k in Q]
def span(a,b):
 return prim(tuple(a[i]*b[j]-a[j]*b[i]for i,j in P))
def wedge(v,c):
 return tuple(c[i]*v[jk]-c[j]*v[ik]+c[k]*v[ij]for i,j,k,jk,ik,ij in Q0)
def hits(v,L):return any(not any(wedge(v,c))for c in L)

from functools import lru_cache
A=json.loads(Path(__file__).with_name('charts.json').read_text())
D=[differences(a)for a in A['integer']]
U=[frozenset(map(prim,S))for S in D]
def anchors(sets):
 H=[min(range(len(sets)),key=lambda i:len(sets[i]))]
 L=sets[H[0]].copy()
 while L:
  j=min(range(len(sets)),key=lambda i:len(L&sets[i]))
  assert len(L&sets[j])<len(L)
  H.append(j);L&=sets[j]
 return H
@lru_cache(None)
def prime_divisors(n):
 r=set();p=2
 while p*p<=n:
  if n%p==0:
   r.add(p)
   while n%p==0:n//=p
  p+=1
 if n>1:r.add(n)
 return r
a=anchors(U)
badpr=set()
for S in D:
 assert (0,)*r not in S
 for v in S:badpr.update(prime_divisors(gcd(*v)))
planes={}
for i,j in combinations(a,2):
 for x,y in product(U[i],U[j]):
  w0=tuple(x[k]*y[l]-x[l]*y[k]for k,l in P)
  b=gcd(*w0)
  if b:
   badpr.update(prime_divisors(b));planes.setdefault(prim(w0),w0)
for w,w0 in planes.items():
 t=next(i for i,S in enumerate(U)if not hits(w,S))
 for v in U[t]:
  g=gcd(*wedge(w0,v));assert g
  badpr.update(prime_divisors(g))
assert badpr=={2,3,5,7}
def norm(x,p):
 a=tuple(y%p for y in x);z=next((v for v in a if v),0)
 return tuple(v*pow(z,-1,p)%p for v in a)if z else a
def plane_key(a,b,p):
 return norm(tuple(a[i]*b[j]-a[j]*b[i]for i,j in P),p)
res=set()
for p in sorted(badpr-{2}):
 F=[{norm(v,p)for v in V}for V in D]
 FF=[S for S in F if (0,)*r not in S]
 I=anchors(FF)
 trial=set()
 for i,j in combinations(I,2):
  for a,b in product(FF[i],FF[j]):
   x=plane_key(a,b,p)
   if any(x):trial.add(x)
 L={(p,x)for x in trial if all(any(not any(k%p for k in wedge(x,c))for c in S)for S in FF)}
 print(p,'residual planes',len(L))
 res.update(L)
assert len(res)==89
def projection(a,b,p):
 R=[]
 for x in (a,b):
  for k,y in R:x=tuple((u-x[k]*v)%p for u,v in zip(x,y))
  k=next(i for i,z in enumerate(x)if z%p)
  R.append((k,tuple(z*pow(x[k],-1,p)%p for z in x)))
 def f(x):
  for k,y in R:x=tuple((a-x[k]*b)%p for a,b in zip(x,y))
  return x
 return f
for z in A['finite']:
 p=z['p'];x=z['x'];y=z['y']
 k=(p,plane_key(x,y,p));assert k in res
 assert len(z['paths'][0])==9 and z['ell']==8
 differences(z['paths'],projection(x,y,p))
 res.remove(k)
assert not res
print(len(A['integer']),'integer charts;',len(planes),'rational candidates; all 89 residual planes verified')
