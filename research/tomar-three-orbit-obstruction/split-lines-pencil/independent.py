"""Least-element exact covers for the reduced affine base family."""
from itertools import combinations,product,permutations
from collections import defaultdict,Counter
import json

def bits(U):
 while U:
  b=U&-U;U^=b;yield b.bit_length()-1
def mask(C):return sum(1<<x for x in C)
def exact(U,S,first=False):
 I=defaultdict(list)
 for r in S:
  for b in bits(r):I[b].append(r)
 def rec(A):
  if not A:
   yield ();return
  i=next(bits(A))
  for P in I[i]:
   if P&A!=P:continue
   for Q in rec(A^P):
    yield (P,*Q)
    if first:return
 return rec(U)
P=list(product(range(3),repeat=3));pi={p:i for i,p in enumerate(P)}
T=tuple(sorted({tuple(sorted((x,y,pi[tuple((-a-b)%3 for a,b in zip(P[x],P[y]))])))
                for x,y in combinations(range(27),2)}))
M=[mask(q)for q in T]
assert len(T)==117
cols=[mask(g for g in range(3)if len({P[a][g]for a in t})==1)for t in T]
R=[mask(i for i,x in enumerate(cols)if x==r)for r in range(7)]
def class_rows():
 I=[[x for x,q in enumerate(T)if p in q]for p in range(27)]
 def go(U,Q):
  if not U:yield Q;return
  x=next(bits(U))
  for y in I[x]:
   if M[y]&U==M[y]:yield from go(U^M[y],Q|1<<y)
 return go((1<<27)-1,0)
C=sorted(set(class_rows()));assert len(C)==17641
B=[sorted({tuple(sorted(C0))for C0 in exact(R[m],[q for q in C if q&R[m]==q])})
   for m in range(7)]
assert tuple(map(len,B))==(46,4,4,1,4,1,1)
live=[];allowed=[]
for d in range(3):
 parts=tuple(i for i in range(7)if not i>>d&1)
 support=mask(i for j in parts for i in bits(R[j]))
 CC=[r for r in C if r&support==r and all((r&R[j]).bit_count()==len(B[j][0])for j in parts)]
 assert len(CC)==1080
 pos=[(r,[mask(i for i,C0 in enumerate(B[j]) if all((q&r).bit_count()==1 for q in C0))for j in parts])for r in CC]
 valid={}
 for f in product(*(range(len(B[j]))for j in parts)):
  rows=[r for r,D in pos if all(x>>y&1 for x,y in zip(D,f))]
  if not next(exact(support,rows,True),None):continue
  valid[f]=(tuple(rows),support)
 assert len(valid)==28
 live.append((parts,valid))
class_sets=[]
for k in product(*(range(len(B[j]))for j in range(7))):
 if all(tuple(k[j]for j in parts)in ok for parts,ok in live):class_sets.append(k)
assert len(class_sets)==28
print('independent exact all 2,944 bases, active',len(class_sets),flush=True)
D={t:i for i,t in enumerate(T)}
motion=defaultdict(list)
for b,t in enumerate(T):
 a,z=map(P.__getitem__,t[:2]);d=tuple((y-x)%3 for x,y in zip(a,z))
 if next(x for x in d if x)==2:d=tuple(2*x%3 for x in d)
 motion[d].append(b)
natural=tuple(sorted(mask(v)for v in motion.values()))
def roles(y):return tuple(sorted(q for i,j in enumerate(y)for q in B[i][j]))
pick=next(k for k in class_sets if roles(k)!=natural)
base=roles(pick);orbs=set()
for s in permutations(range(3)):
 for eps,v in product(product((1,2),repeat=3),P):
  w=[pi[tuple((eps[i]*p[s[i]]+v[i])%3 for i in range(3))]for p in P]
  g=[D[tuple(sorted(w[x]for x in t))]for t in T]
  orbs.add(tuple(sorted(mask(g[x]for x in bits(q))for q in base)))
K={roles(y)for y in class_sets}
assert len(orbs)==27 and K-orbs=={natural}
print('exact orbit split 27 nonnatural + 1 natural, natural directions validated',flush=True)
data=[]
for parts,ret in live:
 rows,support=ret[tuple(pick[j]for j in parts)]
 C0=[tuple(tuple(bits(q))for q in p)for p in exact(support,rows)]
 data.append(C0)
 assert len(set(C0))==len(C0)
 print('orbit representative candidates',len(rows),'resolutions',len(C0),flush=True)
assert sorted(map(len,data))==[6,12,12]
for U,V in combinations(data,2):
 assert all(max(len(set(a)&set(b))for a in A for b in B)>=2 for A,B in product(U,V))
print('no compatible pair in any nonnatural case',flush=True)
open('TERMINAL.json','w').write(json.dumps(data,separators=(',',':')))
