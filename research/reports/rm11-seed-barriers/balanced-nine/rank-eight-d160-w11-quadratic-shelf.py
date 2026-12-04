#!/usr/bin/env python3
"""A modulo-four spectral sieve plus the exact affine-code short-shelf census."""
from pathlib import Path
from runpy import run_path
from random import Random
p=Path(__file__).parent
solve=run_path(str(p/'rank-eight-d162-few-flips-unpaired-moments.py'))['solve']
res=run_path(str(p/'rank-eight-d162-w8-residual-exact.py'))['res']
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
alpha=(2,2,-1,2,-1,2)
dual=(-1,2,2,-1,-1,2)
beta=(-1,1,1,-1,-1,1)
J,R=res(18,4)
cap=max(dot(alpha,z) for z in R)
assert cap==119
for q in J:
 for a in range(12):
  x,y=sorted(min(t,29-t) for t in (a+q,a+18-q))
  if x>=9:assert alpha[q-4]+dual[x-9]+dual[y-9]>=0
bs=lambda w:1 if w%4 in (2,3) else -1
assert all(bs(w)==bs(29-w)==-(-1)**((w*(w-1)//2)%2) for w in range(30))
Q={0,16,32,64,128,256,-16,-32,-64,-128}
gram={1-q for q in Q}
rand=Random(113823)
checks=0
for _ in range(160):
 M=rand.sample(range(256),29)
 vals=[sum((d&x).bit_count()%2 for x in M) for d in range(256)]
 q=[(w*(w-1)//2)%2 for w in vals]
 assert q[0]==0
 e=sum(1-2*b for b in q)
 assert e in Q and dot([bs(w) for w in vals[1:]],[1]*255)==1-e
 for _ in range(40):
  x=rand.randrange(256);y=rand.randrange(256);z=rand.randrange(256)
  B=lambda x,y:q[x^y]^q[x]^q[y]
  assert B(x^y,z)==B(x,z)^B(y,z)
  checks+=1
print('quadratic controls',160,checks)
V=solve(29,9,41,11)
V1=[v for v in V if not v[2] or cap+dot(dual,v)-dual[2]>=0]
V2=[v for v in V1 if dot(beta,v) in gram and (dot(beta,v)!=-255 or not v[1] and not v[2] and not v[5])]
V3=[v for v in V2 if 3*v[0]<=55]
price=lambda a:3*a[0]+2*(a[1]+a[2])
assert [len(v) for v in [V,V1,V2]]==[1545,831,149]
assert min(map(price,V3))==80
print('profile filters',*[len(v) for v in [V,V1,V2,V3]])
print('minimum baseline pair cost',min(map(price,V3)))
print('minimizers',sorted(tuple(v) for v in V3 if price(v)==80))
print('At least 42 short dirs cost at least 84 without the census.')
print('For actual pair budget 55, 2*zero-pair + one-pair qualifying directions >=25.')
