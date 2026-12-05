"""KTS(27) from a cyclic strong starter and an arbitrary compatible STS(13) two-block starter."""
from itertools import combinations
from collections import Counter
from pathlib import Path
G=set(range(13))
dx=lambda x,y: min((x-y)%13,(y-x)%13)
def go(R,Ds,Ss,L):
 if not R:
  yield tuple(sorted(L));return
 a=min(R)
 for b in sorted(R-{a}):
  d=dx(a,b);s=(a+b)*7%13
  if d not in Ds:yield from go(R-{a,b},Ds|{d},Ss|{s},L+[(a,b)])
def sums(C):return {dx(a,b):7*(a+b)%13 for a,b in C}
base=list(go(G-{0},set(),{0},[]));print('all cyclic outer matchings',len(base))
def candidates():
 for A in base:
  S=sums(A)
  for B in base:
   C=sums(B); c={d:(C[d]-S[d])%13 for d in range(1,7)}
   if len({0,*c.values()})!=7:continue
   U=G-{0,*c.values()}
   for y,z in combinations(sorted(U-{min(U)}),2):
    M=(min(U),y,z);N=tuple(sorted(U-set(M)))
    if {dx(a,b)for t in (M,N)for a,b in combinations(t,2)}==set(range(1,7)):
     yield A,B,tuple(sorted((M,N))),c
raw=list(candidates());print('valid cyclic starter pairs and interior partitions',len(raw))
def mul(C,f):
 return tuple(sorted(tuple(sorted(x*f%13 for x in c))for c in C))
seen=set();path=Path('mixed/doublingall');path.mkdir(parents=True,exist_ok=True);n=0
for A,C,N,q in raw:
 key=min((mul(A,f),mul(C,f),mul(N,f))for f in range(1,13))
 if key in seen:continue
 seen.add(key); n+=1; P=[]
 for t in range(13):
  R=[tuple(sorted((t,t+13,26)))]+[tuple(sorted(((q[dx(a,b)]+t)%13,13+(a+t)%13,13+(b+t)%13)))for a,b in C]
  R.extend(tuple(sorted((v+t)%13 for v in U))for U in N)
  assert Counter(u for row in R for u in row)==Counter(range(27))
  P.append(R)
 assert Counter(e for row in P for b in row for e in combinations(b,2))==Counter(combinations(range(27),2))
 (path/f'{n:04d}.sts').write_text(''.join(' '.join(map(str,t))+'\n'for R in P for t in R))
print('resolutions modulo units',n)
