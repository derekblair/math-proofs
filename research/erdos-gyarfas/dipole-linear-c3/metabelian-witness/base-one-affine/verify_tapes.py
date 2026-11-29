"""Backward suffix accumulation in a literal Z² Laurent exponent lattice."""
from collections import Counter
WORDS = ('20101201021021210210102102120121','10101201210102102012102101020120')
for w in WORDS:
 assert len(w)==32 and all(x!=y for x,y in zip(w,w[1:]+w[:1]))
 e=[0,0];lamps=Counter()
 for j,z in reversed(list(enumerate(w))):
  if z=='0':continue
  d=int(z)-1
  if j&1:
   e[d]-=1;lamps[z,tuple(e)]-=1
  else:
   lamps[z,tuple(e)]+=1;e[d]+=1
 assert e==[0,0] and not +lamps and not -lamps
 print('PASS universal integer-Laurent closure:',w)
