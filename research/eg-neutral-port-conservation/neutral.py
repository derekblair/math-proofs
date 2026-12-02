"""Exact decorated facial-word support functions (standard-library only)."""
from functools import lru_cache
from itertools import product
from fractions import Fraction

# Edge-end tokens: U,M,N=neutral, Q=short at nonneutral port, L=long.
U,M,N,Q,L=range(5)
INV=(U,M,N,L,Q)
# Corner class -> allowed pair(s) of left/right endpoint tokens.
DART=(((U,U),),((M,M),),((N,Q),(Q,N)),((L,L),))
KEY=((U,Q),(M,Q),(N,Q),(Q,Q))
SGN={}
def edge(a,b):return tuple(sorted((a,b)))
def mate(e):return edge(*(INV[x] for x in e))
for i,e in enumerate(KEY):
 SGN[e]=(i,1)
 SGN[mate(e)]=(i,-1)

def step(a,b):
 e=edge(a,b)
 i,v=SGN.get(e,(0,0))
 return tuple(v*(j==i) for j in range(4))

def contribution(a,b,w):
 i,v=SGN.get(edge(a,b),(0,0))
 return v*w[i]

def fcount(f):
 d,u,m,s,k=f
 assert d==u+m+s and 0<=k<=s and d>=3
 return u,m,s-k,k

@lru_cache(None)
def maximum(f,w):
 counts=fcount(f)
 j=next(i for i,x in enumerate(counts) if x)
 rest=tuple(x-(i==j) for i,x in enumerate(counts))
 def run(a,b):
  @lru_cache(None)
  def recurse(last,rem):
   if not any(rem):return contribution(last,a,w)
   return max(contribution(last,c,w)+recurse(z,tuple(x-(i==t) for i,x in enumerate(rem)))
       for t,x in enumerate(rem) if x for c,z in DART[t])
  return recurse(b,rest)
 return max(run(*x) for x in DART[j])

def tail_bound(w):
 """Cost per Q or L token, returned as coefficients of S and long counts."""
 q=max(0,*w[:3],Fraction(w[3],2))
 l=max(0,*(-c for c in w[:3]),Fraction(-w[3],2))
 return q,2*l-q

def balanced_row(faces,w):
 """Upper-bound row requested as negative potential maxima; RHS zero."""
 return [-maximum(f,w) for f in faces]

def directions(B=1):
 # Fourth independent direction removed modulo old identity; third coefficient =0.
 for a,b,c in product(range(-B,B+1),repeat=3):
  if (a,b,c)!=(0,0,0):yield a,b,0,c

# Decorated neighbor-slot Hall capacity. Degree-compatible words can have
# identical colors and nevertheless use different neutral/nonneutral ports.
from itertools import combinations_with_replacement
EDGES=tuple(combinations_with_replacement(range(5),2))
EI={e:i for i,e in enumerate(EDGES)}
CLASS=(0,1,2,2,3)
COLOUR=(0,1,2,2,2)
TARGET=(4,8,16,32)

def bit(e):
 return 1<<EI[e]

@lru_cache(None)
def contact(A,B,targets=TARGET):
 mask=0
 for e in EDGES:
  opp=mate(e)
  ca=[sum(CLASS[t]==i for t in e) for i in range(4)]
  cb=[sum(CLASS[t]==i for t in opp) for i in range(4)]
  if any(d>c for c,d in zip(fcount(A),ca)) or any(d>c for c,d in zip(fcount(B),cb)):
   continue
  d=A[0]+B[0]-2
  m=A[2]+B[2]-sum(COLOUR[t]==1 for t in e)
  s=A[3]+B[3]-sum(COLOUR[t]==2 for t in e)
  k=A[4]+B[4]+sum(t==N for t in e)-sum(t in (Q,L) for t in e)
  assert 0<=k<=s
  if not any(d+m+2*s+k<=p<=d+2*m+6*s for p in targets):
   mask|=bit(e)
 return mask

@lru_cache(None)
def cap(f,mask):
 counts=fcount(f)
 j=next(i for i,x in enumerate(counts) if x)
 rest=tuple(x-(i==j) for i,x in enumerate(counts))
 def run(a,b):
  @lru_cache(None)
  def recurse(last,rem):
   if not any(rem):return bool(mask&bit(edge(last,a)))
   return max(bool(mask&bit(edge(last,c)))+recurse(z,tuple(x-(i==t) for i,x in enumerate(rem)))
       for t,x in enumerate(rem) if x for c,z in DART[t])
  return recurse(b,rest)
 return max(run(*x) for x in DART[j])

def reflected_mask(mask):
 return sum(bit(mate(e)) for i,e in enumerate(EDGES) if mask>>i&1)

def hall(f,faces,mask,F):
 """Return (face coefficients, presence coefficient, RHS), a valid row."""
 J=[int(contact(f,g)&~mask==0) for g in faces]
 assert faces.count(f)==1
 return J,max(0,f[0]+1-cap(f,mask)),F+J[faces.index(f)]
