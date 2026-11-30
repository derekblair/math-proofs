from random import Random
from itertools import combinations
# Phase maps relative to fixed A=1 stem.
L=(0,2,1,3);R=(0,3,1,2)
for d in (2,3):
 assert set((L.index(d),R.index(d))) in ({1,2},{1,3})
assert L.index(1)==R.index(1)==2 # tau identifies the two nonstem cardinalities.
# Exact tau-invariant disjoint endpoint bounds control, not physical profiles.
RNG=Random(745)
E=set();F=set();seen=set()
for x in range(1024):
 if x in seen:continue
 p,v=x>>5,x&31;y=(p<<5)|(v^p)
 seen.update((x,y))
 (E if RNG.getrandbits(1) else F).update((x,y))
def widths(P):
 ans=[]
 for i,j in combinations(range(6),2):
  d=((1<<i)^(1<<j))&31;a,b=d,d<<5
  ans.append(len({min(x,x^a,x^b,x^a^b) for x in P}))
 return ans
assert not E&F and len(E)==528 and len(F)==496 and min(widths(E))==233 and min(widths(F))==228
print('exact disjoint tau-stable abstract endpoints:',len(E),len(F),'min pair-merged widths',min(widths(E)),min(widths(F)))
# For a vector-quotient check by direct partition, the remaining line collides
# with a full-pair kernel iff both corresponding mark pairs agree.
for p in combinations(range(6),2):
 q0=((1<<p[0])^(1<<p[1]))&31
 for z in combinations(range(6),2):
  q1=((1<<z[0])^(1<<z[1]))&31
  for c in (q0,q0<<5,q0^(q0<<5)):
   assert (c in (q1,q1<<5,q1^(q1<<5)))==(p==z)
