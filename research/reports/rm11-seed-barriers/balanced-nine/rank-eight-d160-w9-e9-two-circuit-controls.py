#!/usr/bin/env python3
from collections import Counter
from itertools import combinations
from random import Random

cuts=(6,48,64,126)
def span(xs):
 R={0}
 for x in xs:R|={r^x for r in R}
 return R
assert len(span(cuts))==16
partitions=[((cuts[0],cuts[j]),tuple(cuts[i] for i in range(1,4) if i!=j)) for j in range(1,4)]
for a,b in partitions:
 A,B=span(a),span(b)
 assert len(A)==len(B)==4 and A&B=={0}
 assert all(x in A|B for x in cuts)
# Exhaust every pair of linear planes to verify exactly three coverings.
planes=set(frozenset(span((a,b))) for a,b in combinations(sorted(span(cuts)-{0}),2))
cover={frozenset((A,B)) for A,B in combinations(planes,2) if set(cuts)<=A|B}
assert cover=={frozenset((frozenset(span(a)),frozenset(span(b)))) for a,b in partitions}
print('projected two-plane partitions',partitions)

def direct(S,W):
 return {frozenset((a,b,c,d)) for a,b,c,d in combinations(S,4)
         if a^b^c^d==0 and {a^x for x in (a,b,c,d)}==W}
def orbit(S,W):
 return {Q for x in S if x==min(Q:=frozenset(x^y for y in W)) and Q<=S}
rng=Random(192635)
passcounts=Counter()
for t in range(1600):
 A,B=map(span,partitions[t%3])
 x,y=rng.sample(range(128),2)
 a={x^q for q in A};b={y^q for q in B}
 S=set(rng.sample(range(128),rng.randrange(9,13)))
 if t%4:S|=a|b
 while len(S)>13:S.remove(rng.choice(sorted(S-(a|b))))
 for W in (A,B):assert direct(S,W)==orbit(S,W)
 for u in orbit(S,A):
  for v in orbit(S,B):
   assert len(u&v)<=1
   passcounts[len(u&v)]+=1
print('random two-plane controls',1600,dict(passcounts))
for X in combinations(range(8),6):
 M=set(X)
 rel=[Q for Q in combinations(M,4) if Q[0]^Q[1]^Q[2]^Q[3]==0]
 assert len(rel)==3
 assert len(set().union(*map(set,rel)))==6
 assert all(sum((x^d) in M for x in M)//2>=2 for d in range(1,8))
print('six-of-eight triple circuit controls',28)
