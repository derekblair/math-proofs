"""Independent checks of every alleged one-special terminal survivor."""
from pathlib import Path
from itertools import permutations,combinations
from collections import Counter
import sys

def unpack(a):return {64*i+j for i,w in enumerate(a) for j in range(64) if w>>j&1}
A=tuple((0,)+p for p in permutations((1,2,3)))
def recode(x,p):
 v=[2*(x>>(i+4)&1)+(x>>i&1) for i in range(4)]
 return sum(((p[z]&1)+16*(p[z]>>1))<<i for i,z in enumerate(v))
def is_rich(f):
 return any({(p<<4)+v for v in range(16)}<=f for p in range(16)) or any(
  {(p<<4)+v for p in range(16)}<=f for v in range(16))
E={sum(1<<i for i in q if i<4) for q in combinations(range(5),2)}
FP=[set()]+[{(x,y)} for x in range(5) for y in range(5) if abs(x-y)<=1]+[
 {(i,i+1),(i+1,i)} for i in range(4)]
R=Counter()
for line in Path(sys.argv[1]).read_text().splitlines():
 row=list(map(lambda t:int(t,16),line.split()))
 assert len(row)==42
 x,y=unpack(row[:4]),unpack(row[4:8])
 assert x and y and x.isdisjoint(y)
 assert all(any(a+c>=4 and b+d>=4 for (a,b) in FP[i] for (c,d) in FP[j])
            for i,j in zip(row[9:24],row[25:40]))
 k,l=row[-2:]
 assert (k,l) in {(2,1),(3,0)}
 assert is_rich(x)==(k==3) and is_rich(y)==(l==1)
 s,t=(len(x),len(y)) if k==3 else (len(y),len(x))
 assert s>128 and t<=8
 D={p^q for p in x for q in y}
 hull={recode(w,p) for w in D for p in A}
 for u in E:
  assert {f^g for f in hull for g in (0,u,16*u,17*u)}==set(range(256))
 R[k,l,len(x),len(y)]+=1
print("independent literal survivor checks",sum(R.values()),sorted(R.items()))
