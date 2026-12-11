from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
from sys import argv
p=Path(__file__).parent
rng=Random(824761)
for r in map(int, argv[1:] or (9,8,7,6)):
 P={}
 for l in (p/f'w13-rank{r}-pair-profile-1122.log').read_text().splitlines():
  if l.startswith('correction rank'):continue
  H,n=l.split()
  P[tuple(map(int,H.split(',')))]=int(n)
 assert P
 def repeated(h):return sum(h[2:])
 d=max(map(repeated,P))
 print('rank',r,'histograms',len(P),'max repeated',d,'ordinary short minimum',52-d,'deficient-or-punctured short minimum',60-d)
 # Completely independent direct pair differences on true point sets of the prescribed rank.
 for _ in range(1000):
  S=[0]+[1<<i for i in range(r)]
  S+=rng.sample(sorted(set(range(1<<r))-set(S)),12-r)
  c=Counter(x^y for x,y in combinations(S,2))
  h=Counter(c.values())
  n4=sum(k*(k-1)//2*v for k,v in h.items())
  assert n4%3==0
  key=(n4//3, *(h[i] for i in range(1,7)))
  assert key in P
print('1000 independent point-set controls per rank')
