#!/usr/bin/env python3
"""Exact weight-distribution tests on the unique even subcode of the affine code."""
from pathlib import Path
from runpy import run_path
from math import comb
from random import Random
from collections import Counter
p=Path(__file__).parent
solve=run_path(str(p/'rank-eight-d162-few-flips-unpaired-moments.py'))['solve']
def K(n,j,a):
 return sum((-1)**i*comb(a,i)*comb(n-a,j-i) for i in range(max(0,j-n+a),min(j,a)+1))
def ext(n,lo,v):
 E={0:1}|{(a if a%2==0 else n-a):x for a,x in enumerate(v,lo)}
 zero=n-sum(w*c for w,c in E.items())//128
 if zero not in(0,1) or sum(w*c for w,c in E.items())!=128*(n-zero):return
 m=n-zero  # puncture the unique zero column, if present
 T=[sum(c*K(m,j,w) for w,c in E.items()) for j in range(m+1)]
 if any(t<0 or t%256 for t in T) or T[1] or T[2]:return
 return E,zero,T
G={0,16,32,64,128,256,-16,-32,-64,-128}
for n in (29,27,25):
 V=solve(n,9,255,11)
 base=[v for v in V if (sum(c*(-1)**((a if a%2==0 else n-a)//2) for a,c in enumerate(v,9))+1) in G]
 W=[(v,info) for v in base if (info:=ext(n,9,v))]
 b={29:11,27:10,25:9}[n]
 f=lambda v:sum(v[:b-8])
 assert (len(V),len(base),len(W))=={29:(20963,8687,7589),27:(770,313,286),25:(11,6,6)}[n]
 print(n,'affine',len(V),'gauss',len(base),'even',len(W),'punctures',Counter(u[1] for v,u in W),'short min',min(f(v) for v,u in W),'old',min(map(f,base)),flush=True)
 for ell in (0,1):
  Q=[v for v,u in W if u[1]==ell]
  if Q:print(' zero column',ell,'short',min(map(f,Q)), 'profile',min(Q,key=f),'size bins min',tuple(map(min,zip(*Q))))
 if n==29:
  c=(-1,2,2,-1,-1,2)
  X=[v for v,u in W if v[0]<=18 and (not v[2] or 117+sum(a*b for a,b in zip(c,v))>=0)]
  m=min(v[0]*3+2*(v[1]+v[2]) for v in X)
  assert (len(X),m)==(6630,86)
  print('W11 combined',len(X),m)
  P={}
  for l in (p/'w11-correction-pair-profiles-1032.log').read_text().splitlines():
   if l.startswith('relation-dim'):
    r=int(l.split('original-rank=')[1].split()[0]);P[r]=[]
   elif ',' in l:
    key,_=l.split();P[r].append(tuple(map(int,key.split(','))))
  for r,profiles in sorted(P.items(),reverse=True):
   for narrow in (None,0,1):
    triples=[]
    for u in profiles:
     for v,info in W:
      c9,c10,c11=v[:3]
      if c9>sum(u[3:]) or c11 and 117+sum(a*b for a,b in zip(c,v))<0:continue
      if narrow is not None and info[1]!=narrow:continue
      z=max(0,c10+c11-sum(u[2:])+c9,(3*c9+2*(c10+c11)-54)//2)
      triples.append((z,max(0,z-u[1]),v))
    l,z=min(q[0] for q in triples),min(q[1] for q in triples)
    assert (l,z)=={8:{None:(44,0),0:(52,5),1:(44,0)},
                   7:{None:(38,0),0:(46,5),1:(38,0)}}[r][narrow]
    print('W11 rank',r,'puncture',narrow,'short low pairs',l,'zero pairs',z)
 if n==27:
  puncture_min=min(f(v) for v,u in W if u[1])
  assert puncture_min==60
  print('W13 punctured short minimum',puncture_min,'low-pair minimum',puncture_min-39)
 if n==25:
  print('W15 prior bound intersection',[v for v,u in W if v[0]>=55])
rng=Random(34282)
for n in (25,27,29):
 for i in range(300):
  S=rng.sample(range(256),n)
  z=0
  for x in S:z^=x
  weights=[sum((d&x).bit_count()%2 for x in S) for d in range(1,256)]
  V=Counter(min(w,n-w) for w in weights)
  # random cases can have lower weight; use zero-filled bins
  result=ext(n,1,[V[a] for a in range(1,(n+1)//2)])
  assert result is not None and result[1]==int(z in S)
  assert Counter([0]+[sum((d&(x^z)).bit_count()%2 for x in S) for d in range(1,256)])==Counter({w:c for w,c in result[0].items() if c})
print('900 independent direct translated-code checks')
