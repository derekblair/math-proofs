#!/usr/bin/env python3
"""Enumerate the exact projected opposite occupancies for d=2,3,4."""
from itertools import product
from collections import Counter
from functools import reduce
from operator import xor
for d in (2,3,4):
 n=1<<d
 Y=[y for y in range(n) if y.bit_count()>=3]
 valid=[]
 odd_zero=0
 for ch in product((-1,0,1),repeat=len(Y)):
  J=[y for y,s in zip(Y,ch) if s]
  if len(J)%2 and reduce(xor,J,0)==0:odd_zero+=1
  # Walsh at zero is 20; nonzero weight-one/two rows are zero; others ±4 or zero.
  z=[20+4*sum(s*(1-2*((x&y).bit_count()%2))for s,y in zip(ch,Y)) for x in range(n)]
  if all(t>=0 and not t%n for t in z):
   valid.append(sorted(t//n for t in z))
 print(d,'spectra',3**len(Y),'odd zero-XOR masks',odd_zero,'valid',len(valid),'cell histograms',sorted(Counter(tuple(v)for v in valid).items()))
 assert len(valid)=={2:1,3:2,4:16}[d]
