from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
P=Path(__file__).parent
rng=Random(68374)
def rank(S):
 b={}
 for x in S:
  while x:
   i=x.bit_length()-1
   if i not in b:b[i]=x;break
   x^=b[i]
 return len(b)
for r in (6,7,8,9):
 R={tuple(map(int,l.split()[0].split(','))) for l in (P/f'w13-repeat-span-rank{r}-1152.log').read_text().splitlines() if l[0].isdigit()}
 assert R
 for i in range(1100):
  S=[0]+[1<<j for j in range(r)]
  S+=rng.sample(sorted(set(range(1<<r))-set(S)),12-r)
  C=Counter(x^y for x,y in combinations(S,2));H=Counter(C.values())
  A4=sum(n*(n-1)//2*c for n,c in H.items())
  assert A4%3==0
  d=rank([x for x,c in C.items() if c>=2])
  assert (A4//3,*(H[i] for i in range(1,7)),d) in R
print('4400 direct correction-point span and histogram comparisons')
