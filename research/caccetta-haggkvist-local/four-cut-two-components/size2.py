from fast_family import *
from functools import cache
@cache
def cover_count(mask):
 out=0
 for f in range(16):
  a=sum(1 for i,t in enumerate(T)if (mask>>i&1) and not (positions[i]&f))
  out+=(-1)**f.bit_count()*(1<<a)
 return out
C={full}
for m in N:C|={x&m for x in C}
fc={}
for z in sorted(C,key=int.bit_count,reverse=True):
 fc[z]=cover_count(common(z))-sum(w for x,w in fc.items()if x&z==z)
 assert fc[z]>=0
pairs=sum(a*cover_count(z)for z,a in fc.items())
assert pairs%2==0
print('intersection closures',len(C),'exact two-component raw supports',pairs//2)
