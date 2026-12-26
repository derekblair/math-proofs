"""Enumerate normalized deficient rank-six phase flags of an eight-site side."""
from pathlib import Path
import sys
k=int(sys.argv[1])
from collections import Counter
src=Path(__file__).with_name('rank-eight-d160-w19-high-hulls.py').read_text()
exec(src.split('for k in (12,14,16,18):')[0])
assert k in (8,10,12,14,16)
mask=63
for e in range(2,7):
 extra=(1<<e)-1
 for g in (-1,1):
  a=[((7-2*x.bit_count()+g*(-1)**((x&extra).bit_count()%2)+130)%3)-1 for x in range(64)]
  w=2*sum(t!=0 for t in a)
  A=[2*t for t in H(a)]+[0]*64
  if dp(k,halfxor(k,A)):print('half',e,w,g,0,0)
  for v in ( ((1<<i)-1)^(((1<<j)-1)<<e) for i in range(e+1) for j in range(7-e) ):
   for b in (0,1):
    F=[int(x<64)*(b^((x&v).bit_count()&1)) for x in range(128)]
    if dp(k,constxor(k,A,F)):print('flag',e,w,g,b,v)
