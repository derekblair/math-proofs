"""Exact boundary abstractions from all non-full four-mark rooted states."""
from itertools import permutations
from collections import defaultdict
import sys

def rows(path):
 for line in open(path):
  if not line.strip():continue
  f,c=line.split()
  assert len(c)==16
  flux=int(f,16)
  yield flux,tuple(map(int,c))

def recode(index):
 x=[index&3,index>>2&3,index>>4&3]
 return x+[1^x[0]^x[1]^x[2]]

def classes(path):
 shapes={3:defaultdict(list),4:defaultdict(list)}
 valsrows=list(rows(path)); assert len(valsrows)==len(set(valsrows))==2871
 for f,c in valsrows:
  vals=[recode(i) for i in range(64) if f>>i&1]
  for perm in permutations(range(4)):
   present=[c[1<<i]>0 for i in perm]
   k=sum(present)
   if k not in shapes or present!=[i<k for i in range(4)]:continue
   activeEx=perm[2:k]
   wrong=False
   def mask(m):return sum(1<<perm[i] for i in range(4) if m>>i&1)
   for a in range(1,1<<(k-2)):
    if c[mask(a<<2)]<4:wrong=True;break
   if wrong:continue
   b=frozenset(x[perm[1]] for x in vals if not any(x[i] for i in activeEx))
   assert b
   p=min(c[mask(1|(a<<2))] for a in range(1<<(k-2)))
   q=min(c[mask(2|(a<<2))] for a in range(1<<(k-2)))
   shapes[k][(b,p,q)].append((f,c,perm))
 return shapes
D=classes(sys.argv[1])
for k,S in D.items():
 print('k',k,'distinct boundary envelopes',len(S))
 for (b,p,q),vs in sorted(S.items(),key=lambda kv:(len(kv[0][0]),sorted(kv[0][0]),kv[0][1:])):
  print(sorted(b),p,q,len(vs))
for (b,p,q) in D[4]:
 for (f,x,y) in D[4]:
  assert b&f or p+x<4 or q+y<4,((b,p,q),(f,x,y))
print('4+4 with two shared marks always flows')
