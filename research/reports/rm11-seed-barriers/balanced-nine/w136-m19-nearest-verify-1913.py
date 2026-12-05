from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path
import json
import runpy

def folds(n,i):return min(i,n-i)


def matrices(A,B,t,rel):
 rows=[i for i,a in enumerate(A) if a]
 cols=[j for j,b in enumerate(B) if b]
 pats=[a for a in range(1<<t) if not rel or ((a&rel).bit_count()%2)==0]
 hist=Counter(a.bit_count() for a in pats)
 bins=Counter(folds(t,a.bit_count()) for a in pats)
 gs=sorted(bins)
 J=sorted(hist)
 lout=19-t
 mm=512//len(pats)
 b=[A[i] for i in rows]+[B[j] for j in cols]+[bins[g]*256//len(pats) for g in gs]
 base=len(b)
 b+=[0]*(2*len(J))
 def mom1(r,j):return mm*sum(2*((a&r).bit_count()%2)-1 for a in pats if a.bit_count()==j)
 def mom2(r,j):return 2*mm*sum(1-2*((a&r).bit_count()%2) for a in pats if a.bit_count()==j)
 xyz=[]; upper=[]
 for i in rows:
  for j in range(min(i,t)+1):
   if not hist[j]:continue
   k=folds(19,i+t-2*j)
   if k not in cols:continue
   v=[0]*len(b);v[rows.index(i)]=1;v[len(rows)+cols.index(k)]=1
   v[len(rows)+len(cols)+gs.index(folds(t,j))]=1
   l=i-j
   f=2*l-lout
   v[base+J.index(j)]+=f
   v[base+J.index(t-j)]-=f
   v[base+len(J)+J.index(j)]+=f*f-lout
   v[base+len(J)+J.index(t-j)]+=f*f-lout
   xyz.append(v)
   ub=1 if l<=2 else comb(lout,l-2)//comb(l,2)
   upper.append(hist[j]*ub)
 def rep(r):return min(r,r^rel) if rel else r
 singles={rep(1<<j) for j in range(t)}
 for r in sorted({rep(r) for r in range(1,1<<t)}-{0}):
  assert not rel or ((r^rep(r)).bit_count()%2)==0
  par=r.bit_count()&1
  if par and r in singles:continue # these columns are already in E
  v=[0]*len(b)
  for j in J:
   v[base+(0 if par else len(J))+J.index(j)]=-(mom1(r,j) if par else mom2(r,j))
  xyz.append(v)
  upper.append(1 if par else lout//2)
 M=len(xyz)
 b+=upper
 out=[v+[int(i==j) for j in range(M)] for i,v in enumerate(xyz)]
 out += [[0]*(len(b)-M)+[int(i==j) for j in range(M)] for i in range(M)]
 return b,out

base=runpy.run_path("w136-m19-exact-coset-1902.py")
cert=json.loads(Path("w136-m19-nearest-joints-1913.certs.json").read_text())
seen=set()
for w in (24,27):
 values=[]
 for A,D in base["profiles"]():
  for B in sorted(set(base["vectors"](D,w))):
   values.append((A,B,next(i for i,b in enumerate(B) if b)))
 excluded=[]
 for i,(A,B,t) in enumerate(values):
  key=str((w,i))
  if key not in cert:continue
  seen.add(key)
  want=[0] if t<4 else [0,15]
  assert [a for a,_ in cert[key]]==want,(key,cert[key])
  for a,vec in cert[key]:
   b,cols=matrices(A,B,t,a)
   y=tuple(map(Fraction,vec))
   assert len(y)==len(b),key
   assert sum(x*v for x,v in zip(y,b))<0,key
   assert all(sum(x*v for x,v in zip(y,row))>=0 for row in cols),key
  excluded.append(i)
 live=set(range(len(values)))-set(excluded)
 counts=len(excluded),len(live),len({values[i][0] for i in live})
 assert counts=={24:(1,18,7),27:(11,47,9)}[w],counts
 print(w,"exact exclusions; signed and unsigned profiles left:",counts)
assert seen==set(cert)
