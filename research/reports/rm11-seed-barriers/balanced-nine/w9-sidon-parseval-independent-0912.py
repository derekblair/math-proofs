#!/usr/bin/env python3
"""Independent direct lift masks, low-pivot reduction, and Parseval cap."""
import itertools, json, sys
from collections import Counter

S = [0,1,2,4,8,16,32,64,57,86,115,124]
columns = [(1<<i)|(1<<j) for i in range(7) for j in range(i,7)]
features = [sum(1<<i for i,m in enumerate(columns) if d&m==m) for d in range(128)]
A = [sum((s&d).bit_count()&1 for s in S) for d in range(128)]
energy = 128*19
count=0
mins=[]
caps=[]
broad_caps=[]
by=Counter()
for line in open(sys.argv[1]):
 row=json.loads(line)
 P=row["projected"]
 # Fix the global-complement symmetry by taking bit zero to be zero.
 labels=[n for n in range(0,512,2) if all((m&n).bit_count()%2==b for m,b in row["rows"])]
 assert len(labels)==1
 T=[p+(128 if labels[0]>>i&1 else 0) for i,p in enumerate(P)]
 U=set()
 for k in (2,4):
  for X in itertools.combinations(T,k):
   z=0
   for x in X:z^=x
   U.add(z)
 M=[]
 ds=[]
 for d in range(1,128):
  values=[w for w in range(-17,20,4) if all(
   12<=t<=19 and (t not in (12,19) or d+128*h in U)
   for h,t in enumerate((A[d]+(19-w)//2,A[d]+(19+w)//2)))]
  assert values
  D=tuple(tuple(w for w in values if (19-w)%8==j*4) for j in (0,1))
  ds.append(D)
  if not all(D):
   M.append(features[d]+((1<<28) if D[1] else 0))
 broad_caps.append(19*19+sum(max(w*w for w in l+r) for l,r in ds))
 piv=[]
 for j in range(28):
  idx=next((i for i,v in enumerate(M) if v>>j&1),None)
  if idx is not None:
   m=M.pop(idx)
   M=[v^m if v>>j&1 else v for v in M]
   piv.append((j,m))
 assert not any(M)
 free=[j for j in range(28) if all(j!=k for k,v in piv)]
 local=0
 for bits in itertools.product((0,1),repeat=len(free)):
  g=(1<<28)+sum(x<<j for x,j in zip(bits,free))
  for j,v in reversed(piv):
   if (g&v).bit_count()&1:g|=1<<j
  assert all((v&g).bit_count()%2==0 for j,v in piv)
  possible=[D[(F&g).bit_count()%2] for D,F in zip(ds,features[1:])]
  assert all(possible)
  lo=19*19+sum(min(w*w for w in D) for D in possible)
  hi=19*19+sum(max(w*w for w in D) for D in possible)
  assert not lo<=energy<=hi
  if hi<energy:by["cap"]+=1
  if lo>energy:by["floor"]+=1
  caps.append(hi);mins.append(lo);local+=1
 count+=local
assert len(broad_caps)==88 and count==4175
print("cases/assignments",len(broad_caps),count)
print("parseval target",energy)
print("independent exclusions",dict(by))
print("max cap / min floor / raw cap range",max(caps),min(mins),min(broad_caps),max(broad_caps))
