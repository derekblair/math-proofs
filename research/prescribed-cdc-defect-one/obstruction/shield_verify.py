"""Independent literal verifier and exact bottom-up deleted-flow search."""
from collections import Counter
from functools import cache
from pathlib import Path
import json
x=json.loads(Path(__file__).with_name('shield.json').read_text())
T=[tuple(e)for e in x['tree']]; S=x['prescribed']; C=x['cover']
N=42; L=22; A=[[]for _ in range(N)]
for a,b in T:A[a].append(b);A[b].append(a)
pos={u:i for i,P in enumerate(S)for u in P}
assert set(pos)==set(range(L))
def edges(C):
 return [tuple(sorted((a,b)))for P in C for a,b in zip(P,P[1:]+P[:1])]
def reachable(es):
 R={0};Q=[0]
 for a in Q:
  for u,v in es:
   if a==v:u,v=v,u
   if a==u and v not in R:R.add(v);Q.append(v)
 return len(R)==N
assert len(T)==N-1 and reachable(T)
F=list(map(lambda e:tuple(sorted(e)),T))+edges(S)
assert len(set(F))==63 and all(a!=b for a,b in F)
assert Counter(sum(F,()))=={v:3 for v in range(N)}
assert all(reachable(F[:i]+F[i+1:])for i in range(63))
assert all(len(P)>=3 and len(set(P))==len(P)for P in C)
assert all(P in C for P in S)
assert Counter(edges(C))=={e:2 for e in F}

def nz4(gone):
 r=next(i for i in range(L)if i!=gone)
 def buf(v,p):return p<<(2*pos[v])if pos[v]<3 else 0
 @cache
 def rec(a,v,p):
  if v<L:return frozenset([buf(v,p)])
  K=[b for b in A[v] if b not in (a,gone)]
  if len(K)==1:return rec(v,K[0],p)
  assert len(K)==2
  q,s=(i for i in (1,2,3)if i!=p)
  b,c=K
  return frozenset(x^y for j,k in ((q,s),(s,q))for x in rec(v,b,j)for y in rec(v,c,k))
 return buf(r,1) in rec(r,A[r][0],1)
assert not nz4(-1)
assert all(not nz4(u)for u in range(L))
print('literal 42-vertex connected simple cubic bridgeless graph; tree complement; 21 prescribed CDC members verified')
print('exact independent tree DP: NZ4 absent on original quotient and on each of 22 single leaf-edge deletions')
