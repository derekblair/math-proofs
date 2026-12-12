"""All rank-six P=U dimension-three graph subgroups, up to six-label permutations."""
from itertools import combinations, permutations, product
from collections import Counter

def span(b):
 s={0}
 for x in b:s|={v^x for v in s}
 return s
Pspaces={tuple(sorted(span(b))) for b in combinations(range(1,32),3) if len(span(b))==8}
assert len(Pspaces)==155
def basis(P):
 b=[];S={0}
 for u in sorted(P):
  if u not in S:b.append(u);S|={x^u for x in S}
 assert len(b)==3 and S==set(P)
 for u in range(1,32):
  if u not in S:b.append(u);S|={x^u for x in S}
 assert len(b)==5 and len(S)==32
 return b
P6=[]
for p in permutations(range(6)):
 P6.append(tuple(sum(((x if i<5 else x|(x.bit_count()%2)<<5)>>i&1)<<p[i]
                     for i in range(6) if p[i]<5) for x in range(32)))
all_H={}
for P in sorted(Pspaces):
 b=basis(P);f=[0]*32
 for i in range(1,32):f[i]=f[i&(i-1)]^b[(i&-i).bit_length()-1]
 assert len(set(f))==32 and set(f[:8])==set(P)
 for phi in product(range(4),repeat=3):
  vals=[0]*8
  for i in range(1,8):vals[i]=vals[i&(i-1)]^phi[(i&-i).bit_length()-1]
  if any(vals[i]==0 and 1<=f[i].bit_count()<=2 for i in range(1,8)):continue
  H=frozenset((f[i],f[(vals[i]<<3)+j]) for i in range(8) for j in range(8))
  assert len(H)==64
  all_H[H]=(b,phi)
covered=set();representatives=[];freq=Counter()
for H,(bases,phi) in all_H.items():
 if H in covered:continue
 Z={frozenset((M[p],M[v]) for p,v in H) for M in P6}
 assert Z<=all_H.keys()
 covered|=Z
 freq[len(Z)]+=1
 representatives.append((bases,phi,len(Z)))
assert len(covered)==len(all_H)
print('# rank-six graph subgroups',len(all_H),'orbits',len(representatives),'size histogram',sorted(freq.items()))
for b,phi,n in representatives:
 print(*b,*phi,n)
