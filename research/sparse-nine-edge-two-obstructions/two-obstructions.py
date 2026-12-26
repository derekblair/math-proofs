from ast import literal_eval
from itertools import permutations
from math import factorial
from pathlib import Path
import re,sys

raw_ear,p11=map(Path,sys.argv[1:])
A={}
for l in p11.read_text().splitlines():
 p=re.match(r'^([^ ]+) (\(.*\)) \d+ \(',l)
 if p:
  try:A[literal_eval(p[2])]=p[1]
  except (ValueError,SyntaxError):pass
assert len(A)==132
def E(s):
 n,ks=s
 assert n==6 and all(l==m==1 for u,v,l,m in ks)
 return tuple((u,v) for u,v,_,_ in ks)
def auto(es):
 return sum({tuple(sorted((p[u],p[v]))) for u,v in es}==set(es) for p in permutations(range(6)))
def tri(es):
 return sum((i,j) in es and (i,k) in es and (j,k) in es for i in range(6) for j in range(i+1,6) for k in range(j+1,6))
def canon(es,n=6):
 return min(tuple(sorted(tuple(sorted((p[u],p[v]))) for u,v in es)) for p in permutations(range(n)))
tagged={}
for x in raw_ear.read_text().splitlines():
 if not x.startswith('MISSING '):continue
 pat=literal_eval(x[8:].split(" deg ")[0])
 if pat in A:
  assert A[pat]!='K5'
  print("P11-ALREADY-COVERED",A[pat],pat)
 else:
  es=E(pat); t=tri(es)
  assert sorted(sum(v in e for e in es) for v in range(6))==[3]*6 and t in (0,2)
  name={0:"K3,3",2:"prism"}[t]
  assert name not in tagged
  a=auto(es); assert a=={0:72,2:12}[t]
  tagged[name]=canon(es)
  # All edge-bijective labeled maps of a 9-matching onto B:
  maps=factorial(9)*2**9
  assert maps%a==0
  mu=factorial(2)**6
  assert (maps//a)*mu*a//maps==64
  print("REMAINING",name,"aut",a,"matchings9-coefficient",64,pat)
assert len(tagged)==2
assert sum(x.startswith('MISSING ') for x in raw_ear.read_text().splitlines())==15

def parts(k,word=()):
 if len(word)==k:yield word;return
 for i in range(max(word,default=-1)+2):yield from parts(k,word+(i,))
def small_coeff(es,k):
 a={name:0 for name in tagged}
 for p in parts(k):
  if max(p)!=5:continue
  Q=tuple(tuple(sorted((p[u],p[v]))) for u,v in es)
  if any(u==v for u,v in Q) or len(set(Q))!=9:continue
  key=canon(Q)
  for name,word in tagged.items():
   if key==word:
    import functools
    from operator import mul
    w=functools.reduce(mul,[factorial(p.count(i)-1) for i in range(6)],(-1)**(k-6))
    a[name]+=w
 return a
for name,seed in sorted(tagged.items()):
 pure=small_coeff(seed,6)
 assert pure=={key:int(key==name) for key in tagged}
 first=next(u for u in seed if 0 in u)
 split=tuple((6,first[1]) if e==first else e for e in seed)
 co=small_coeff(split,7)
 assert co[name]<0 and all(v<=0 for v in co.values())
 print("COEFFICIENT",name,"pure",pure,"one-split",co)
print("NINE-EDGE-TWO-OBSTRUCTIONS-PASS")
