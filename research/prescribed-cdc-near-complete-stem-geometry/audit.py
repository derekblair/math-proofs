from itertools import combinations,permutations,product
from collections import Counter
from functools import cache
G=tuple(combinations(range(6),2))[1:]
B=3*(1<<20)
p=[(0,1,2,3,4,5)]
group=tuple(a+j for a in ((0,1),(1,0)) for j in permutations(range(2,6)))
rename=tuple(tuple(G.index(tuple(sorted((p[a],p[b])))) for a,b in G) for p in group)
def canon(P):
 return min(tuple(sorted(tuple(sorted(r[i] for i in s)) for s in P)) for r in rename)
V=[]
for z in product(range(4),repeat=5):
 if not any(z):continue
 z=(0,*z)
 V.append(tuple((0,2,1,3)[z[a]^z[b]] for a,b in G))
@cache
def baseline(fragment):
 M=tuple(x for x in fragment if x)
 if not M:return B
 if len(M)==1:return B//3
 z=0
 for x in M:z^=x
 return B//(3*2**(len(M)-2+int(bool(z or len(M)>=3 and len(set(M))==1))))
@cache
def exact_bound(pairs):
 ALL=set(i for a in pairs for i in a)
 ans=0
 for spec in V:
  rem=tuple(x for i,x in enumerate(spec) if x and i not in ALL)
  shifts=[((),1)]
  denominator=1
  for s,t in pairs:
   x,y=spec[s],spec[t]
   if x==y==0:continue
   if x==y:shifts=[];break
   opts=[x^y] if x and y else [q for q in (1,2,3) if q!=(x or y)]
   denominator*=2
   shifts=[(t+(u,),m) for t,m in shifts for u in opts]
  v=sum(baseline(rem+d)*m for d,m in shifts)//denominator
  ans+=min(v,baseline(tuple(q for q in spec if q)))
 return ans
def missing_path(S):return set(G[S[0]])^set(G[S[1]])=={0,1}
def linked(S):return bool(set(G[S[0]])&set(G[S[1]]))
def shape_rule(P):
 if len(P)==1:
  x,y=G[P[0][0]],G[P[0][1]]
  return bool(set(x)&set(y)&{0,1})
 A=[a for a in P if linked(a)]
 if not A:return False
 if any(not missing_path(a) for a in A):return True
 if len(A)==2:return False
 D=next(a for a in P if a not in A)
 return sum(bool(set(G[v])&{0,1}) for v in D)==1
C=Counter()
W=Counter()
import sys
with open(sys.argv[1]) as f:
 assert next(f).strip()==f'denominator {B}'
 for l in f:
  i,j,r,s,p=map(int,l.split());Q=((i,j),) if s<0 else ((i,j),(r,s))
  assert exact_bound(canon(Q))==p
  assert (p<B)==shape_rule(Q)
  C[len(Q)]+=1
  if p<B:W[len(Q)]+=1
assert C=={1:91,2:3003} and W=={1:12,2:2400}
print(dict(C),dict(W),exact_bound.cache_info().currsize,'independent orbit checks')
