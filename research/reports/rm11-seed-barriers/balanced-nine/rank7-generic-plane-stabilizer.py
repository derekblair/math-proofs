from itertools import permutations
from pathlib import Path
import sys,json
def dot(x,y):return (x&y).bit_count()&1
def im(m,B):
 p=0
 for i,v in enumerate(B):
  if m>>i&1:p^=v
 return p
def span(B):return {im(m,B) for m in range(1<<len(B))}
def basis_for(s):
 o=min(s);B=[]
 for x in sorted(s):
  if x^o not in span(B):B.append(x^o)
 return o,B
key,Hs,Js,short,twist=sys.argv[1:]
h,j=int(Hs,16),int(Js,16);twist=int(twist);short=[int(x) for x in short.split(',')]
H={x for x in range(32) if h>>x&1};J={x for x in range(32) if j>>x&1}
A=[abs(sum(1-2*dot(x>>2,y) for x in short)) for y in range(32)]
ordered=sorted((S for S in (H,J) if len(basis_for(S)[1])==5),key=len)
assert ordered
small=ordered[0];origin,basis=basis_for(small)
inv={im(m,basis):m for m in range(32)}
assert len(inv)==32
S=[inv[x^origin] for x in small]
actions={};matches=0
for z,*rest in permutations(small,6):
 B=[x^z for x in rest]
 if len(span(B))!=32:continue
 if {z^im(k,B) for k in S}!=small:continue
 matches+=1
 M=lambda y:im(inv[y],B)
 b=z^M(origin)
 if small==H:b0,b1=b,twist^M(twist)^b
 else:b0,b1=twist^M(twist)^b,b
 if {M(y)^b0 for y in H}!=H or {M(y)^b1 for y in J}!=J:continue
 if any(A[M(y)]!=A[y] for y in range(32)):continue
 site=tuple(sum(dot(x,M(1<<i))<<i for i in range(5)) for x in range(32))
 actions.setdefault(site,(b0,b1))
assert tuple(range(32)) in actions
Path(f'{key}-plane-actions.inc').write_text(''.join(' {'+','.join(map(str,s))+'},\n' for s in sorted(actions)))
print(key,'small target cardinality',len(small),'automorphisms',matches,'compatible',len(actions))
