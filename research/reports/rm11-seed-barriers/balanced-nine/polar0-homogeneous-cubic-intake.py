"""Audit a published cubic coset table without copying the table into this repo."""
import sys
from pathlib import Path
from collections import Counter
def fwht(V):
 V=list(V)
 for b in (1,2,4,8,16,32,64):
  for j in range(128):
   if j&b:continue
   x,y=V[j],V[j^b];V[j]=x+y;V[j^b]=x-y
 return V
def code(s):return sum(1<<(ord(c)-ord('a')) for c in s)
forms=[l.split('=',1)[1].strip() for l in Path(sys.argv[1]).read_text().splitlines() if l.startswith('anf=')]
assert len(forms)==179 and len(set(forms))==179
C=Counter();interior=[]
for s in forms:
 m=[code(x) for x in s.split('+') if x!='0']
 assert all(k.bit_count() in (2,3) for k in m)
 W=fwht([1-2*(sum((x&v)==v for v in m)&1) for x in range(128)])
 if any(w%32 for w in W):continue
 d=tuple(sum(abs(w)==u for w in W) for u in (0,32,64,96,128))
 C[d]+=1
 if d==(115,12,1,0,0):
  a=next(x for x,w in enumerate(W) if abs(w)==64)
  A=sorted(x^a for x,w in enumerate(W) if w)
  assert A==[0,2,3,4,5,6,7,8,9,16,17,24,25]
  interior.append(s)
assert len(interior)==1
print('terminal classified affine-coset representatives',len(forms),'granular',sum(C.values()),
      'matching spectrum',len(interior))
print('derived singleton set:',A)
