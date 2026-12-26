from itertools import permutations
from pathlib import Path
def dot(x,y):return (x&y).bit_count()&1
def image(m,B):
 p=0
 for i,v in enumerate(B):
  if m>>i&1:p^=v
 return p
J={x for x in range(32) if 0x360101c8>>x&1}
A=[abs(sum(1-2*dot(x,y) for x in (0,1,2,2,2,2,4,5,8,16))) for y in range(32)]
basis=[5,4,11,19,26]; origin=3
inv={image(m,basis):m for m in range(32)}
assert len(inv)==32
S=[inv[x^origin] for x in J]
actions={}
all_aut=0
for o,*tail in permutations(J,6):
 B=[x^o for x in tail]
 if len(set(image(x,B) for x in range(32)))!=32:continue
 if {o^image(m,B) for m in S}!=J:continue
 all_aut+=1
 M=lambda y:image(inv[y],B)
 if M(2)!=2:continue
 if any(A[M(y)]!=A[y] for y in range(32)):continue
 site=tuple(sum(dot(x,M(1<<j))<<j for j in range(5)) for x in range(32))
 b=o^M(origin)
 actions.setdefault(site,b)
print('all affine target automorphisms:',all_aut,'quotient and modulation compatible linear actions:',len(actions))
records=[(s,actions[s]) for s in sorted(actions)]
assert all(tuple(range(32))==s or s!=tuple(range(32)) for s,b in records)
Path('u92-plane-actions.inc').write_text(''.join(' {'+','.join(map(str,s))+'},\n' for s,b in records))
for x,b in records[:15]:print(b,x)
