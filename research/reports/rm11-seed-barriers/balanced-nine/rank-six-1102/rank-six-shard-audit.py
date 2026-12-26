from collections import Counter
from hashlib import sha256
from pathlib import Path
from itertools import product
import re
p=Path(__file__).parent
def check(f,k,j):
 s=f.read_text()
 assert s.startswith(f'k={k} paired={j} ')
 A=re.findall(r'^p=([0-9]+) capacity=([0-9]+) means=([0-9]+)$',s,re.M)
 assert [int(i) for i,t,v in A]==list(range(j,2))
 assert not any(int(v) for i,t,v in A) and not re.search(r'^live ',s,re.M)
 return [int(t) for i,t,v in A]
def chi(x,y):return 1-2*((x&y).bit_count()&1)
def sites(a,b,u,v,w):
 Z=[x for x in range(64) if (7-2*x.bit_count()+u*chi(x,a)+v*chi(x,b)+130)%3==1]
 assert len(Z)*2+w==128
 return [str(v) for v in Z]
P=[''.join(x) for x in product('012',repeat=2)]
w=p/'w78-sharded-1112'
W=[tuple(l.split()) for l in (w/'manifest').read_text().splitlines()]
assert W==[('prefix',i) for i in P]+[('pair',i) for i in sites(3,12,-1,-1,78)]
files=[]
Sum=Counter()
for mode,key in W:
 j=int(mode=='pair'); f=w/f'{mode}-{key}.out'
 A=check(f,12,j)
 Sum[j,0]+=1
 for i,t in enumerate(A,j):Sum[j,i+1]+=t
 files.append(str(f.relative_to(p)))
print('half W78 all 34 shards terminal; counts and pair capacities',sorted(Sum.items()))
z=p/'zero-sharded-1112'
Z=[tuple(l.split()) for l in (z/'manifest').read_text().splitlines()]
expected=[]
for k,a,b,u,v,w,f,m,pairs in [(8,15,51,1,1,72,1,0,[0]),(10,15,51,1,1,72,1,0,[0]),(12,15,51,1,1,72,1,0,[0,1]),(12,7,11,-1,-1,84,1,3,[1])]:
 for j in pairs:
  for i in (P if not j else sites(a,b,u,v,w)):
   expected.append(tuple(map(str,(k,a,b,u,v,w,f,m,j,i))))
assert Z==expected
D=Counter(); M=Counter()
for row in Z:
 f=z/('-'.join(row)+'.out')
 k,a,b,u,v,w,g,m,j,i=row
 key=(k,w,j)
 if not f.is_file():M[key]+=1;continue
 check(f,int(k),int(j))
 D[key]+=1
 files.append(str(f.relative_to(p)))
print('zero additional terminal by (count,weight,occupied pair)',sorted(D.items()),'not terminal',sorted(M.items()))
for f in files:print(sha256((p/f).read_bytes()).hexdigest(),f)
