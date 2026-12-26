from itertools import permutations
from pathlib import Path
def dot(x,y):return (x&y).bit_count()&1
def image(m,B):
 p=0
 for i,v in enumerate(B):
  if m>>i&1:p^=v
 return p
def span(B):return {image(m,B) for m in range(1<<len(B))}
H={x for x in range(32) if 0x9006c442>>x&1}
J={x for x in range(32) if 0x15544000>>x&1}
A=[abs(sum(1-2*dot(x,y) for x in (0,1,2,2,2,4,8,15,16,17))) for y in range(32)]
origin=min(H);basis=[]
for x in sorted(H):
 if (x^origin) not in span(basis):basis.append(x^origin)
inv={image(m,basis):m for m in range(32)}
assert len(inv)==32
S=[inv[x^origin] for x in H]
actions={}
all_aut=0
for o,*tail in permutations(H,6):
 B=[x^o for x in tail]
 if len(span(B))!=32:continue
 if {o^image(m,B) for m in S}!=H:continue
 all_aut+=1
 M=lambda y:image(inv[y],B)
 b0=o^M(origin)
 b1=2^M(2)^b0
 if {M(y)^b1 for y in J}!=J:continue
 if any(A[M(y)]!=A[y] for y in range(32)):continue
 site=tuple(sum(dot(x,M(1<<j))<<j for j in range(5)) for x in range(32))
 actions.setdefault(site,(b0,b1))
print('principal target automorphisms:',all_aut,'all three conditions:',len(actions))
Path('u98-plane-actions.inc').write_text(''.join(' {'+','.join(map(str,s))+'},\n' for s in sorted(actions)))
