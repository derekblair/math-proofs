from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import factorial
import contextlib,io,runpy
with contextlib.redirect_stdout(io.StringIO()):
 G=runpy.run_path('sizing.py')
bits=G['bits']
KINDS=('5-star','4-star','joined33','separate33')
def edge(a,b):return min(a,b),max(a,b)
@lru_cache(None)
def cube(n,allowed=None):
 return ([sum(1<<i for i in range(1<<n) if i.bit_count()%2==j) for j in (0,1)],
         [sum(1<<(x^(1<<d)) for d in range(n) if allowed is None or edge(x,x^(1<<d)) in allowed) for x in range(1<<n)])
def pm(n,A,B,allowed=None):
 _,N=cube(n,allowed)
 if not A:
  if not B:yield ()
  return
 u=(A&-A).bit_length()-1
 for v in bits(N[u]&B):
  for rest in pm(n,A^(1<<u),B^(1<<v),allowed):yield (edge(u,v),)+rest
def stems(n,B,allowed=None):
 Q,N=cube(n,allowed);X,Y=(B&q for q in Q)
 if X.bit_count()>Y.bit_count():X,Y=Y,X
 x,y=X.bit_count(),Y.bit_count()
 def emit(kind,R,mask):
  A,Z=(mask&q for q in Q)
  assert A.bit_count()==Z.bit_count()
  return kind,tuple(sorted(R)),A,Z
 if (x,y)==(5,9):
  for u in bits(X):
   for L in combinations(bits(N[u]&Y),5):
    yield emit('5-star',[edge(u,v) for v in L],B^((1<<u)|sum(1<<v for v in L)))
  for u in bits((X|Q[(next(bits(X))).bit_count()%2])^X):
   for L in combinations(bits(N[u]&Y),4):
    yield emit('4-star',[edge(u,v) for v in L],B^sum(1<<v for v in L))
  A,Z=X,X
 elif (x,y)==(7,7):
  for u in bits(X):
   for v in bits(N[u]&Y):
    for L in combinations(bits(N[u]&Y&~(1<<v)),2):
     ds={u^w for w in L}
     for R in combinations(bits(N[v]&X&~(1<<u)),2):
      if ds&{v^w for w in R}:continue # repeating creates a triple square
      M=sum(1<<w for w in (u,v,*L,*R))
      yield emit('joined33',[edge(u,v)]+[edge(u,w) for w in L]+[edge(v,w) for w in R],B^M)
  A,Z=X,X|Y
 else:return
 for u in bits(A):
  for v in bits(Z):
   if ((u^v).bit_count()%2)==0 and (x,y)==(7,7):continue
   if (x,y)==(5,9) and (u>=v or not ((X>>v)&1)):continue
   if (x,y)==(7,7) and not ((Y>>v)&1):continue
   for L in combinations(bits(N[u]&B&~(1<<v)),3):
    dL=sum(1<<w for w in L)
    for R in combinations(bits(N[v]&B&~(1<<u)&~dL),3):
     M=(1<<u)|(1<<v)|dL|sum(1<<w for w in R)
     yield emit('separate33',[edge(u,w) for w in L]+[edge(v,w) for w in R],B^M)

def states(n,B,allowed=None):
 seen=set()
 for k,R,A,Z in stems(n,B,allowed):
  for G0 in pm(n,A,Z,allowed):
   C=tuple(sorted(R+G0));assert len(C)==len(set(C))==9 and C not in seen
   seen.add(C);d=Counter(v for e in C for v in e)
   assert sum(1<<u for u,a in d.items() if a%2)==B
   yield k,C

def mark(i):
 row=list(map(int,list(open('markers.in'))[i].split()));x0,x1,x2,a,k,l,*v=row
 P=sorted(set(v[:l])^set(v[l+1:]));A=sum(1<<x for x in P)
 d=x0^x1^x2^a;dims=[j for j in range(8) if j!=k]
 target=tuple(((d>>j)^(d>>k))&1 for j in dims);assert sum(target) in (1,3)
 Bs=sorted({w^A for w in (G['odds'] if v[l]%2 else G['even_shift'](P)) if (w^A).bit_count()==14})
 return row,target,Bs
def sizing(cap=100000):
 for i,line in enumerate(open('markers.in')):
  row=list(map(int,line.split()));a,b,c,d,k,*_=row;t=a^b^c^d
  if sum(((t>>j)^(t>>k))&1 for j in range(8) if j!=k)>=5:continue
  _,_,Bs=mark(i);N=Counter();L=Counter();nb=0
  for B in Bs:
   bb=False
   for k,R,A,Z in stems(7,B):
    bb=True;N[k]+=1;L[k]+=factorial(A.bit_count())
   nb+=bb
   if sum(L.values())>cap:break
  print(i,len(Bs),nb,tuple(N[k] for k in KINDS),tuple(L[k] for k in KINDS),sum(L.values()),'CAPPED' if sum(L.values())>cap else 'EXACT')
if __name__=='__main__':sizing()
