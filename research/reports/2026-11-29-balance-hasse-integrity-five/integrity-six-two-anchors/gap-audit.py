from importlib.machinery import SourceFileLoader
from itertools import combinations
from functools import lru_cache
from math import comb
from random import Random
from collections import defaultdict
import json
P=SourceFileLoader('local','local-types.py').load_module()
def shift(x,s):return (x&3)|((x&~3)<<s)
def merge(T):
 D=[0,0];s=0
 for q in T:
  D[0]|=shift(q[0],s);D[1]|=shift(q[1],s)
  D.extend(shift(x,s) for x in q[2:]);s+=len(q)-2
 return tuple(D)
def poly(D):
 d=P.anchor_profiles(D);out=defaultdict(int);s=len(D)-2
 for (a,b),v in d.items():
  i,j=sorted((a,b))
  out[(int(b<a),(i,j-i-1,s-j+1))]+=v
 return dict(out)
def mul(p,q):
 out=defaultdict(int)
 for (o,a),v in p.items():
  for (r,b),w in q.items():
   if o!=r:continue
   term=tuple(x+y for x,y in zip(a,b))
   c=v*w
   for x,y in zip(term,b):c*=comb(x,y)
   out[(o,term)]+=c
 return dict(out)
def literal(D):
 N=(1<<len(D))-1
 @lru_cache(None)
 def f(S):
  if S==N:return 1
  return sum(f(S|1<<x) for x in P.bits(N^S) if not D[x]&~S)
 return f(0)
T=json.load(open('local-types.json'));R=Random(264508)
cnt=0
for mode in (0,1):
 for _ in range(160):
  C=R.sample(T[mode],R.randrange(1,4))
  globalD=merge(C);Q={(0,(0,0,0)):1,(1,(0,0,0)):1}
  for D in C:Q=mul(Q,poly(D))
  assert sum(Q.values())==literal(globalD)
  idx=[list(range(2+sum(len(x)-2 for x in C[:i]),2+sum(len(x)-2 for x in C[:i+1]))) for i in range(len(C))]
  i,j=sorted(R.choices(range(len(C)),k=2))
  pair=[i] if i==j else [i,j]
  W=(0,1)+tuple(x for k in pair for x in idx[k])
  if len(W)<4:continue
  for _ in range(6):
   a,b=R.sample(range(len(W)),2)
   event=list(merge([C[k] for k in pair]));event[b]|=1<<a
   Q=poly(event)
   for h,D in enumerate(C):
    if h not in pair:Q=mul(Q,poly(D))
   L=list(globalD);L[W[b]]|=1<<W[a]
   assert sum(Q.values())==literal(L)
   cnt+=1
print('320 exact local/global posets; ',cnt,'ordered event polynomials matched literal ideal DP')
