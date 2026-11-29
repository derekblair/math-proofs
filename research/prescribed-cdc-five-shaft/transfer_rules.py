"""Exact optional sharper compression with ≤3-letter replacement."""
from functools import cache
from itertools import product

@cache
def tr(w):
 S=({0},set(),set())
 for m in w:
  # Start with color 1; colors 2 and 3 are equivalent as final
  # colors by applying the palette automorphism fixing 1.
  S=tuple({z^((x^y)<<(2*m)) for z in S[x-1]}
          | {z^((x2^y)<<(2*m)) for z in S[x2-1]}
          for y in (1,2,3)
          for x,x2 in [tuple(j for j in (1,2,3) if j!=y)])
 return tuple(map(frozenset,S[:2]))
A=list(product(range(5),repeat=2))+list(product(range(5),repeat=3))
R=[(w,*tr(w)) for w in A]
stats=[0]*14
best=()
rules=set()
def rec(w,parities,used):
 global best
 n=len(w)
 stats[n]+=1
 if n>len(best):best=w
 for a in range(min(used+1,5)):
  y=parities[-1]^(1<<a)
  if any((y^p).bit_count()<=1 for p in parities[:-1]):continue
  W=w+(a,)
  good=True
  for i in range(len(W)-2):
   b=W[i:]; s,t=tr(b)
   if (rep:=next((x for x,r,u in R if len(x)<len(b) and r<=s and u<=t),None)) is not None:
    marks=list(dict.fromkeys(b+rep))
    rules.add((tuple(marks.index(x) for x in b),tuple(marks.index(x) for x in rep)))
    good=False
    break
  if good:rec(W,parities+(y,),max(used,a+1))
rec((),(0,),0)
print(stats, best)
for a,b in sorted(rules):print("".join(map(str,a)),"".join(map(str,b)))
