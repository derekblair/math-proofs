from pathlib import Path
from itertools import product
from collections import defaultdict
import numpy as np
H=np.array([[(-1)**((a&b).bit_count()%2) for b in range(4)] for a in range(4)],dtype=int)
U=defaultdict(set);V=defaultdict(set)
for s in product((-8,0,8),(-12,-4,4,12),(-8,0,8),(-12,-4,4,12)):
 j=H@np.array(s)
 if (j%8).any():continue
 j//=4
 h0=s.count(0);h2=s.count(-4)+s.count(4)
 U[abs(j[0])].add((h0+2*h2,h0,*map(int,j[1:]**2//4)))
for s in product((-14,-6,2,10),repeat=4):
 j=H@np.array(s)
 assert (j%8==0).all()
 j//=4;m=s.count(-6)+s.count(2)
 V[j[0]].add((m,*map(int,j[1:]**2//4)))
def model(cats,m):
 rows=[]
 for i,(r,j,n) in enumerate(cats):
    if not n: continue
    for u in U[j]:
     for v in V[r]:
        c,z,a,b,d=u
        k,e,f,g=v
        rows.append((c,z,k,a+e,b+f,d+g,k if r==-8 else 0,*(int(i==ii) for ii in range(len(cats)))))
 X=np.array(sorted(set(rows)),dtype=int).T
 vals=np.array([72-2*m,2,m,1024,1024,1024,6,*(n for _,_,n in cats)])
 up=vals.copy();up[1]=64;up[6]=64
 return X,vals

import json
D=json.loads(Path(__file__).with_name('rank-six-128-t4-moments-certs.json').read_text())
count=0
for name,cat in (
    ('bent',((-12,2,4),(-4,2,12),(-8,2,48))),
    ('coincide',((-12,4,4),(-4,4,12),(-8,0,48))),
    ('disjoint',((-12,0,4),(-4,0,12),(-8,4,16),(-8,0,32)))):
 for m in (24,28,32):
  if m==24 and name!='bent':continue
  X,b=model(cat,m)
  n=len(b)
  W=X.T.tolist()
  for i in (1,6):W.append([-int(i==j) for j in range(n)])
  a,k,y=D[count]
  assert (a,k)==(name,m) and len(y)==n
  assert all(sum(i*j for i,j in zip(r,y))>=0 for r in W)
  assert sum(int(i)*j for i,j in zip(b,y))<0
  count+=1
assert count==len(D)==7
print('Verified',count,'integer moment separators')
