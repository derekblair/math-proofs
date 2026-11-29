from importlib.machinery import SourceFileLoader
from itertools import combinations,permutations
from functools import lru_cache
import json
P=SourceFileLoader('two','local-types.py').load_module()
bits=P.bits
E=[(0,0,0),(0,1,0),(0,0,3),(0,1,3)]
def alltypes(n):
 out={e:set() for e in E}
 for D in P.natural(n,[]):
  R=P.cover(D)
  for A in combinations(range(n),3):
   e=tuple(sum(1<<j for j in range(3) if D[i]>>A[j]&1) for i in A)
   if e not in out:continue
   V=((1<<n)-1)^sum(1<<i for i in A)
   if not P.connected(R,V):continue
   T=min(tuple(sum(1<<j for j in range(n) if D[i]>>O[j]&1) for i in O) for O in (A+X for X in permutations(bits(V))))
   out[e].add(T)
 return out
def vg(D):
 U=P.upside(D)
 def chain(S):return all(not (S&~(D[v]|U[v]|1<<v)) for v in bits(S))
 for i,j in combinations(range(3,len(D)),2):
  if (D[i]|U[i])>>j&1 or (D[i]&7)!=(D[j]&7) or (U[i]&7)!=(U[j]&7):continue
  if D[i]==D[j] and chain(U[i]&~U[j]) and chain(U[j]&~U[i]):return True
  if U[i]==U[j] and chain(D[i]&~D[j]) and chain(D[j]&~D[i]):return True
 return False
@lru_cache(None)
def fibres(D):
 n=len(D);V=(1<<n)-1
 P={0:{(-1,-1,-1):1}}
 for S in range(1<<n):
  if S not in P:continue
  f=P[S];k=S.bit_count()
  for j in bits(V^S):
   if D[j]&~S:continue
   g=P.setdefault(S|1<<j,{})
   for A,v in f.items():
    T=A[:j]+(k,)+A[j+1:] if j<3 else A
    g[T]=g.get(T,0)+v
 return P.get(V,{})
def perfect(D):
 U=P.upside(D);f=fibres(D)
 for i,j in combinations(range(3,len(D)),2):
  if (D[i]|U[i])>>j&1:continue
  A=list(D);A[j]|=1<<i
  h=fibres(tuple(A))
  if all(v<=3*h.get(T,0)<=2*v for T,v in f.items()):return True
 return False
if __name__=='__main__':
 A={e:[] for e in E}
 for n in range(4,7):
  for e,S in alltypes(n).items():
   T=[x for x in sorted(S) if not vg(x) and not perfect(x)]
   print(e,n-3,len(S),len(T),flush=True);A[e]+=T
 json.dump(list(A.values()),open('./types.json','w'))
