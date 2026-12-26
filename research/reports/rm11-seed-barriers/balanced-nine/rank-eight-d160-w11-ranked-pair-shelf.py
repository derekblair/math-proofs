#!/usr/bin/env python3
from pathlib import Path
from runpy import run_path
from itertools import combinations
from random import Random
from collections import Counter
import re
p=Path(__file__).parent
solve=run_path(str(p/'rank-eight-d162-few-flips-unpaired-moments.py'))['solve']
b=(-1,2,2,-1,-1,2);c=(-1,1,1,-1,-1,1)
Q={1-t for t in [0,16,32,64,128,256,-16,-32,-64,-128]}
dot=lambda a,x:sum(j*k for j,k in zip(a,x))
V=solve(29,9,255,11)
A=[v for v in V if v[0]<=18 and (not v[2] or 119+dot(b,v)-b[2]>=0)
   and dot(c,v) in Q and (dot(c,v)!=-255 or not v[1] and not v[2] and not v[5])]
assert len(V)==20963 and len(A)==7728
P={}
for l in (p/'w11-correction-pair-profiles-1032.log').read_text().splitlines():
 if l.startswith('relation-dim'):
  rank=int(re.search(r'original-rank=(\d+)',l)[1]);P[rank]={}
 elif ',' in l:
  key,num=l.split();P[rank][tuple(map(int,key.split(',')))]=int(num)
assert {r:len(x) for r,x in P.items()}=={8:4,7:9}
def limits(v,u):
 c9,c10,c11=v[:3]; _,p1,p2,p3,p4,p5=u
 D=p2+p3+p4+p5
 return max(0,c10+c11-D+c9,(3*c9+2*(c10+c11)-54)//2)
for r,profiles in sorted(P.items(),reverse=True):
 print('original rank',r)
 L=[]
 for u in profiles:
  c3=sum(u[3:])
  S=[v for v in A if v[0]<=c3]
  lo=min(limits(v,u) for v in S)
  z=min(max(0,limits(v,u)-u[1]) for v in S)
  L.append(lo)
  print('pair profile',u,'c9 max',c3,'min short <=1 pair',lo,'min short zero-pair',z)
 print('uniform minimum',min(L))

# Independent minimum-coset controls on generated binary relation codes.
rng=Random(8687557);pairs=[(1<<i)|(1<<j) for i,j in combinations(range(11),2)]
def parity(x):return x|((x.bit_count()%2)<<10)
def span(S):
 R={0}
 for x in S:R|={y^x for y in R}
 return R
for r in (8,7):
 n=0
 while n<1400:
  U={parity(x) for x in span(rng.sample(range(1,1024),10-r))}
  if len(U)!=1<<(10-r) or any(x.bit_count()==2 for x in U):continue
  counts=Counter(min(x^u for u in U) for x in pairs)
  H=Counter(counts.values())
  key=tuple([sum(u.bit_count()==4 for u in U)]+[H[i] for i in range(1,6)])
  assert key in P[r]
  n+=1
print('independent quotient controls',2800)
