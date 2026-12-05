from pathlib import Path
from collections import defaultdict
from itertools import product,combinations_with_replacement
W=22
mom=lambda t:(t[1]+2*t[2])%3
T=[t for t in product(range(11),repeat=3) if sum(t)==W and mom(t)==0]
K=defaultdict(set)
for A in T:
 p,q,r=sorted(A,reverse=True)
 for h in range(3):
  if tuple(A[(v+h)%3] for v in range(3))!=(r,p,q):continue
  for G,J in product(T,repeat=2):
   g=tuple(G[(v-h)%3] for v in range(3))
   d,e,_=[g[v]-J[v] for v in range(3)]
   n=q-p
   assert (n+e-d)%3==0
   u=(n+e-d)//3; H=(u+d,u,u-e)
   assert sum(H)==n
   assert all(H[v]-H[(v+1)%3]==g[v]-J[v] for v in range(3))
   K[(p,q)].add(min(H,H[1:]+H[:1],H[2:]+H[:2]))
Path('MARGINS22.txt').write_text(''.join(' '.join(map(str,t))+'\n' for t in T))
out=[]
for (p,q),D in sorted(K.items(),reverse=True):
 w=f'{p}x{q}'
 S=list(combinations_with_replacement(sorted(D),3));out.append((w,len(S)))
 Path(f'KEYS22-no11-{w}.txt').write_text(''.join(' '.join(str(x) for z in ss for x in z)+'\n' for ss in S))
 print(w,len(D),len(S))
Path('WIDTHS22.txt').write_text(''.join(f'{w} {k}\n' for w,k in out))
print("margins",len(T),T,"raw phase words",len(T)**10)
