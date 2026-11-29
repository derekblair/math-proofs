from itertools import combinations
from functools import cache
W=tuple(sum(1<<j for j in range(8) if (i-j)%8 in (1,4,7)) for i in range(8))
VE=tuple((i,j)for i,j in combinations(range(8),2) if W[i]>>j&1)
types=[b for b in range(1,256)if all((W[i]&b).bit_count()in (1,2) for i in range(8)if b>>i&1)]
def feats(b):
 return frozenset([2*i+(W[i]&b).bit_count()-1 for i in range(8)if b>>i&1]+[16+k for k,(i,j)in enumerate(VE)if b>>i&1 and b>>j&1])
Fs={b:feats(b)for b in types}
allf=range(28)
def relation(B,C,i):
 a=W[i]&B;b=W[i]&C
 return (a.bit_count()==b.bit_count()==1) or (a.bit_count()!=b.bit_count() and not(a&b))
def same(a,b):
 if a==b:return False
 V=[i for i in range(8)if (a&b)>>i&1]
 if any((W[i]&a)==(W[i]&b)for i in V):return False
 return len({relation(a,b,i)for i in V})<=1
com={b:frozenset(c for c in types if same(b,c)) for b in types}
by={f:frozenset(b for b in types if f in Fs[b]) for f in allf}
SQ=sum(1<<j for j in (0,1,4,5))
assert SQ in Fs
count=0
@cache
def visit(ch,rem):
 if not any(rem):return frozenset([ch])
 elig=set(types)-set(ch)
 for t in ch:elig.intersection_update(com[t])
 for f in allf:
  if not rem[f]:elig.difference_update(by[f])
 best=min((f for f in allf if rem[f]),key=lambda f:len(elig&by[f]))
 if len(elig&by[best])<rem[best]:return frozenset()
 out=set()
 for b in sorted(elig&by[best]):
  n=tuple(r-int(f in Fs[b])for f,r in enumerate(rem))
  out.update(visit(tuple(sorted(ch+(b,))),n))
 return frozenset(out)
out=visit((SQ,),tuple(2-int(f in Fs[SQ])for f in allf))
print('types',len(types),'with square solutions',len(out),visit.cache_info())
from collections import Counter
print(Counter(len(x)for x in out))
from pathlib import Path
Path('root-types.txt').write_text(''.join(' '.join(map(str,x))+'\n' for x in sorted(out)))
