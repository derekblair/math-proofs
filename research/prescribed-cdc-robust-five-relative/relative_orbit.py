"""Independent direct-palette validation for a five-mark relative scan."""
from itertools import permutations,combinations
from collections import Counter
from pathlib import Path
import sys

PAL=[(0,)+p for p in permutations((1,2,3))]
def unpack(ws):
 return {64*i+j for i,w in enumerate(ws) for j in range(64) if (w>>j)&1}
def mul(f,p):
 a=[((f>>(4+i)&1)*2+(f>>i&1)) for i in range(4)]
 a.append(a[0]^a[1]^a[2]^a[3])
 b=[p[c] for c in a]
 return sum((((c&2)*8)+(c&1))<<i for i,c in enumerate(b[:4]))
def palette_kind(v):
 a=[((v>>(4+i)&1)*2+(v>>i&1)) for i in range(4)]
 a.append(a[0]^a[1]^a[2]^a[3])
 return tuple(sorted([a.count(1),a.count(2),a.count(3)],reverse=True))
tau=lambda z:z^(z>>4)
lm=lambda z:16*(z&15)+(z>>4)
rm=lambda z:16*((z>>4)^(z&15))+(z&15)
for z in range(256):
 assert {mul(z,p) for p in PAL}=={u(t) for u in [lambda t:t,lm,rm] for t in [z,tau(z)]}
assert Counter(palette_kind(z) for z in range(256))=={
 (0,0,0):1,(2,0,0):30,(4,0,0):15,(1,1,1):60,(2,2,0):90,(3,1,1):60}
if len(sys.argv)>1:
 E={sum(1<<i for i in uv if i<4) for uv in combinations(range(5),2)}
 FP=[set()]+[{(u,v)} for u in range(5) for v in range(5) if abs(u-v)<=1]+[{(u,u+1),(u+1,u)} for u in range(4)]
 rows=0;stats=Counter();types=Counter()
 for line in Path(sys.argv[1]).read_text().splitlines():
  a=list(map(lambda x:int(x,16),line.split()));assert len(a)==44
  X,Y,H=map(unpack,[a[:4],a[4:8],a[8:12]])
  D={x^y for x in X for y in Y}
  assert H==set(range(256))-{mul(x,p) for x in D for p in PAL}
  assert H and len(X)>=244 and len(Y)<=8
  assert all(any(a+c>=4 and b+d>=4 for a,b in FP[i] for c,d in FP[j])
             for i,j in zip(a[13:28],a[29:44]))
  for k in E:
   assert D | {d^k for d in D} | {d^(16*k) for d in D} | {d^(17*k) for d in D}==set(range(256))
  rows+=1;stats[(len(X),len(Y))]+=1
  for k in set(map(palette_kind,H)):types[k]+=1
 assert rows==26
 print('rows',rows,'pair size histogram',sorted(stats.items()))
 print('palette kinds by rows',sorted(types.items()))
else:
 print('All 256 loaded palette orbits and six balanced demand types verified.')
