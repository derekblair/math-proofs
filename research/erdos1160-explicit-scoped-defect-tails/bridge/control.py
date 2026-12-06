from pathlib import Path
import sys
low_text=Path(sys.argv[1]).read_text(encoding="utf-8")
"""Safe rankwise scalar diagnostic for fixed defect envelopes."""
from fractions import Fraction as F
from math import comb
def audit(a,r):
 b=a-2*r;l=2*r+2
 def mark(d):
  if r==2:return 4*b+3*d+19
  if r==3:return 91+13*b+7*d
  return 65*a+5281
 selected=[];outside=[]
 for d in range(1,b+1):
  e=b-d;N=d*(d+1)//2
  good=d>=6 and N-e>=l+2
  lower=l*N-2*l*e-d*d-l*l-3
  old=(d*d+11*d-9*(a-2)-23>=3)
  if good and old and lower>=mark(d)+3:selected.append(d)
  else:outside.append((d*b*(b-d)//2+mark(d),d))
 bits=max(outside)[0]+(len(outside)-1).bit_length()
 return bits,max(outside)[1],min(selected,default=0)

import hashlib
assert hashlib.sha256(low_text.encode()).hexdigest()=="a7c69c51ae424c0f905a2424c70cee2efb726f655056d57782cbb3f72fa66493"
V={"__name__":"pinned_low"};exec(low_text,V)
# 3 log2(a+1) <= a/8 for a>=232, as verified at the boundary and dyadic jumps.
assert F(413,108000)*232**3 > F(7,8)*232**2+F(17,8)*232+8
for r in (2,3,4):
 last=0
 for a in range(43,1025):
  b,d,h=audit(a,r)
  floor=F(2,27)*a**3-F(8,9)*a-F(32,27)-1
  if floor-b<4:last=a
 print("LAST-RAW-FIXED-SHORTFALL",r,last)
for low,high,defects in [(232,326,(2,3)),(631,1024,(2,3,4))]:
 margin=None
 for a in range(low,high):
  Q=F(2,27)*a**3-F(8,9)*a-F(32,27)-1
  if a<=325:
   L=V["uniform_bound_finite"](a)[1]
  else:
   L=F(5,72)*a**3+2*a+2
  H=F(281,4000)*a**3+F(7,8)*a*a+F(9,8)*a+3
  R=[audit(a,r)[0] for r in defects]
  # At most len(defects)+2 residual classes; ceil log count + target factor 8.
  delta=Q-max([L,H]+R)-(len(defects)+1).bit_length()-3
  assert delta>0,(a,delta,L,H,R)
  margin=delta if margin is None else min(margin,delta)
 print("SIMULTANEOUS-FIXED-PATCH",low,high-1,defects,"MIN-BIT-MARGIN",margin)
