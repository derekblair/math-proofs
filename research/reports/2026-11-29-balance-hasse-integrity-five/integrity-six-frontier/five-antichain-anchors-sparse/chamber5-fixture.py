from check import *
import sys
from functools import lru_cache
M=int(sys.argv[1]); FAC2=tuple(map(factorial,range(M+1)))
@lru_cache(maxsize=250000)
def mono2(a,b):
 v=(1,)
 for x,y in zip(a,b):
  w=[0]*(len(v)+x+y+1)
  for i,z in enumerate(v):
   if z:
    for j in range(y+1):
     w[i+x+j+1]+=z*(-1)**j*comb(y,j)*FAC2[i+x+j]//FAC2[i]
  v=tuple(w)
 return sum(x*(FAC2[M]//FAC2[i]) for i,x in enumerate(v))
# Make all fallbacks call same larger-denominator exact integration.
import check
check.mono=mono2
@lru_cache(maxsize=32768)
def prof(t,s):
 return tuple(counts(t,I,s) for I in ordpos)
pairs=[tuple(i for i,I in enumerate(ordpos) if I[a]<I[b]) for a,b in combinations(range(5),2)]
C=Counter()
for line in sys.stdin:
 t,m=map(int,line.split())
 assert 5+t.bit_count()+m.bit_count()<=M
 W=[mono2(v,a) for a,v in zip(prof(t,0),prof(m,1))]
 Z=sum(W); assert Z>0
 print("chambers",sum(W[j] for j in pairs[0]),Z)
 if any(Z<=3*sum(W[i] for i in P)<=2*Z for P in pairs):
  C[(m.bit_count(),0)]+=1;continue
 q=outside(t,m,Z)
 if not q:print('UNRESOLVED',t,m,flush=True)
 C[(m.bit_count(),q or 3)]+=1
print(sorted(C.items()),sum(C.values()),mono2.cache_info(),flush=True)
