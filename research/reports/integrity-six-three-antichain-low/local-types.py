from itertools import combinations,permutations
from functools import lru_cache
import json

def bits(a):
 while a:
  b=a&-a;a^=b;yield b.bit_length()-1

def upside(D):
 U=[0]*len(D)
 for j,S in enumerate(D):
  for i in bits(S):U[i]|=1<<j
 return tuple(U)

def cover(D):
 return tuple(sum(1<<v for v in bits(S) if not any(D[w]>>v&1 for w in bits(S))) for S in D)

def connected(D,V):
 if not V:return True
 U=upside(D);M=V&-V
 while 1:
  Q=M
  for u in bits(M):Q|=(D[u]|U[u])&V
  if Q==M:return M==V
  M=Q

@lru_cache(None)
def maps(n,a,b):
 R=[]
 S=tuple(v for v in range(n) if v not in (a,b))
 for T in permutations(S):
  O=(a,b)+T
  weights=[1<<O.index(i) for i in range(n)]
  M=tuple(sum(weights[v] for v in bits(z)) for z in range(1<<n))
  R.append((O,M))
 return R

def natural(n,D):
 if len(D)==n:yield tuple(D);return
 for I in range(1<<len(D)):
  if all(not D[v]&~I for v in bits(I)):
   yield from natural(n,D+[I])

def enumerate_types(n):
 out=[set(),set()]
 for D in natural(n,[]):
  R=cover(D)
  for a in range(n):
   for b in range(n):
    if a==b or D[a]>>b&1:continue
    ordered=D[b]>>a&1
    if not connected(R,((1<<n)-1)^((1<<a)|(1<<b))):continue
    T=min(tuple(M[D[v]] for v in O) for O,M in maps(n,a,b))
    out[ordered].add(T)
 return [sorted(a) for a in out]

def vg(D):
 U=upside(D)
 def chain(S):return all(not (S&~(D[v]|U[v]|1<<v)) for v in bits(S))
 for i,j in combinations(range(2,len(D)),2):
  if (D[i]|U[i])>>j&1 or (D[i]&3)!=(D[j]&3) or (U[i]&3)!=(U[j]&3):continue
  if D[i]==D[j] and chain(U[i]&~U[j]) and chain(U[j]&~U[i]):return True
  if U[i]==U[j] and chain(D[i]&~D[j]) and chain(D[j]&~D[i]):return True
 return False

def anchor_profiles(D):
 """Exact local orbit counts by ordered (anchor positions), and augmented pair event."""
 n=len(D);V=(1<<n)-1
 P={0:{(-1,-1):1}}
 for S in range(1<<n):
  if S not in P:continue
  f=P[S];k=S.bit_count()
  for j in bits(V^S):
   if D[j]&~S:continue
   g=P.setdefault(S|1<<j,{})
   for (a,b),v in f.items():
    T=(k,b) if j==0 else (a,k) if j==1 else (a,b)
    g[T]=g.get(T,0)+v
 return P.get(V,{})

def perfect_fibre(D):
 U=upside(D);d=anchor_profiles(D)
 for x,y in combinations(range(len(D)),2):
  if (U[x]|D[x])>>y&1:continue
  A=list(D);A[y]|=1<<x
  v=anchor_profiles(A)
  if all(c<=3*v.get(S,0)<=2*c for S,c in d.items()):return True
 return False

if __name__=='__main__':
 C=[[],[]]
 for n in range(3,7):
  T=enumerate_types(n)
  for e in (0,1):
   A=[x for x in T[e] if not vg(x)]
   B=[x for x in A if not perfect_fibre(x)]
   C[e]+=B
   print(e,n-2,len(T[e]),len(A),len(B),flush=True)
 with open('/tmp/vi6-two-anchor/local-types.json','w') as f:json.dump(C,f)
