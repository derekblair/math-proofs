#!/usr/bin/env python3
"""Exact obstruction on three deficient spectral sides in the 13-correction branch."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
from runpy import run_path
from math import comb
from random import Random

p=Path(__file__).parent
solve=run_path(str(p/'rank-eight-d162-few-flips-unpaired-moments.py'))['solve']
rel=lambda w:w.bit_count() in (4,6,8)
shapes={}
for a,b in combinations((w for w in range(512) if rel(w)),2):
 R=tuple(sorted((a,b,a^b)))
 if not rel(R[0]) or not rel(R[1]) or not rel(R[2]):continue
 key=tuple(sorted(w.bit_count() for w in R))
 if key in shapes:continue
 V=Counter(abs(9-2*w.bit_count()) for w in range(256) if w!=0 and (w&a).bit_count()%2==0 and (w&b).bit_count()%2==0)
 assert sum(V.values())==63 and V[9]==0
 shapes[key]=tuple(V[i] for i in (1,3,5,7))
print('rank-six nine-site affine types',sorted(shapes.items()),flush=True)
T=[t for t in combinations_with_replacement((1,3,5,7),3) if sum(t)<=9]
C=[tuple(t.count(i) for i in (1,3,5,7)) for t in T]
fold=lambda q:(27-abs(q))//2
X=[tuple(Counter(fold(a+j*b+k*c) for j,k in product((-1,1),repeat=2))[i] for i in range(9,14)) for a,b,c in T]
for t,c,x in zip(T,C,X):print('quartet',t,c,x)
# Enumerate the seven type counts with exact aggregate small-side marginals.
wanted={tuple(map(sum,zip(*x))) for x in combinations_with_replacement(shapes.values(),3)}
G={0,16,32,64,128,256,-16,-32,-64,-128}
def K(n,j,a):
 return sum((-1)**i*comb(a,i)*comb(n-a,j-i) for i in range(max(0,j-n+a),min(j,a)+1))
def even_out_of_support(v):
 E={0:1}|{(a if a%2==0 else 27-a):x for a,x in enumerate(v,9)}
 if sum(w*c for w,c in E.items())!=128*27:return False
 if sum(c*(-1)**(w//2) for w,c in E.items()) not in G:return False
 T=[sum(c*K(27,j,w) for w,c in E.items()) for j in range(28)]
 return all(t>=0 and t%256==0 for t in T) and T[1]==T[2]==0
A={tuple(v) for v in solve(27,9,255,10) if even_out_of_support(v)}
def witnesses(v):
 for W in sorted(wanted):
  m1,m3,m5,m7=W
  d=m7
  e=v[1]-m5-2*d
  if e<0:continue
  for f in range(m5+1):
   g=v[0]-3-d-f
   c=m5-f
   b=m3-2*e-f-3*g
   a=63-b-c-d-e-f-g
   L=(a,b,c,d,e,f,g)
   if min(L)<0:continue
   if tuple((3 if j==0 else 0)+sum(n*x[j] for n,x in zip(L,X)) for j in range(5))!=v:continue
   assert tuple(sum(n*x[j] for n,x in zip(L,C)) for j in range(4))==W
   yield W,L
B={v for v in A if any(witnesses(v))}
print('distinct aggregate marginals',len(wanted))
print('no-line alternative spectra',len(A-B))
for F,name in ((B,'line'),(A-B,'forbidden if line')):
 if F:
  print(name,'ranges',tuple((min(q),max(q)) for q in zip(*F)))
  print(name,'min pair-budget low chart after removing all 9s',max(0,min(v[1] for v in F)-39))
print('outside support profiles',len(A),'joint profiles',len(B),'minimum short',min(sum(v[:2]) for v in B),
      'minimum size 10',min(v[1] for v in B))
print('line alternative forbids',len(A-B),'original profiles')
# Distinct-coordinate and directly generated affine evaluation controls.
rng=Random(4148)
c=0
while c<400:
 R=rng.sample(range(64),9)
 span={0}
 for x in R[1:]:span|={a^x^R[0] for a in span}
 if len(span)!=64:continue
 c+=1
 D=Counter(abs(sum(1-2*((x&d).bit_count()%2) for x in R)) for d in range(1,64))
 assert tuple(D[k] for k in (1,3,5,7)) in shapes.values()
for t in T:
 for rho in set(product((-1,1),repeat=3)):
  u,v,w=[a*b for a,b in zip(t,rho)]
  H=Counter(fold(u+j*v+k*w) for j,k in product((-1,1),repeat=2))
  assert tuple(H[k] for k in range(9,14))==X[T.index(t)]
print('400 direct affine sets and 56 signed extension controls')
assert (len(shapes),len(T),len(wanted),len(A),len(B))==(6,7,28,179,124)
assert min(sum(v[:2]) for v in B)==60
assert min(v[1] for v in B)==27
assert max(v[0] for v in B)==44
# Count the two-line possibilities and verify the mixed-direction identity.
rows=[r for r in product(range(5),repeat=3) if sum(r)==9]
joint=[M for M in product(rows,repeat=3) if tuple(map(sum,zip(*M)))==(9,9,9)]
motifs=Counter()
for M in joint:
 assert min(map(min,M))>=1
 S=[(i+1,j+1) for i,j in product(range(3),repeat=2) for _ in range(M[i][j])]
 for a,b in product(range(1,4),repeat=2):
  i,j=[next(x for x in range(1,4) if (x&y).bit_count()%2==0) for y in (a,b)]
  w=sum(((a&x).bit_count()+(b&y).bit_count())%2 for x,y in S)
  assert w==18-2*M[i-1][j-1] and min(w,27-w)>=10
 motifs[tuple(sorted(x for row in M for x in row))]+=1
print('two-line admissible matrices',len(joint),'mixed-direction direct controls',len(joint)*9,'motifs',sorted(motifs.items()))
