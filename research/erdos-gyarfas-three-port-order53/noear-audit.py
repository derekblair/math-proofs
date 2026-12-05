import json, re, sys
from pathlib import Path
from math import comb
from collections import defaultdict
cases={}
for kind in ('low','mid','high'):
 name=f'suffix53-noear-{kind}.js'
 raw=Path(name).read_text()
 pairs=json.loads(re.search(r'const cases\s*=\s*(\[\[.*?\]\]);',raw).group(1))
 cases[kind]=(name,pairs)
R=defaultdict(list);tot=[0,0,0,0];nr=0
for kind,(name,cs) in cases.items():
 for a in cs:
  if kind=='high':e,t,k,lo,hi,ns,rej,nodes,calls=a
  else: e,t,lo,hi,ns,rej,nodes,calls=a;k=-1
  md=[1,1,5,7,9,3,2][e] if e<6 else 1
  assert ns==md*(hi-lo)
  R[e,t,k].append((lo,hi));nr+=1
  if '--argv' in sys.argv:
   print(name,e,t,*( ([k,lo] if kind=='high' else [lo]) ))
  for i,b in enumerate([ns,rej,nodes,calls]):tot[i]+=b
expected=set()
for e in range(7):
 for t in range(4):
  for k in ([-1] if e<6 else [0,1]):
   expected.add((e,t,k)); p=0
   for lo,hi in sorted(R[e,t,k]):assert lo==p and hi>lo;p=hi
   target=([7,13,10,3][t] if e==6 and k==1 else comb(6,t)*sum(comb(12-e,3-t-j) for j in range(4-t)))
   assert p==target,(e,t,k,p,target)
assert set(R)==expected and nr==203 and tot==[15035,5027,173978,4686189]
if '--argv' not in sys.argv: print('no-ear groups',len(R),'shards',nr,'totals',tot)
