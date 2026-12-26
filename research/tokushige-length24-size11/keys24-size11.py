from pathlib import Path
from itertools import product,combinations_with_replacement
T=[t for t in product(range(12),repeat=3) if sum(t)==24 and t.count(11)<2]
mom=lambda t:(t[1]+2*t[2])%3
for (label,anchor) in [('11x10',(3,11,10)),('11x9',(4,11,9)),('11x8',(5,11,8)),('11x7',(6,11,7))]:
 S=set()
 for J,G in product(T,repeat=2):
  if (mom(J)-mom(G)-mom(anchor))%3:continue
  a,b,c=(G[i]-J[i] for i in range(3));n=anchor[2]-anchor[1];assert (n+b-a)%3==0
  h=(n+b-a)//3;D=(h+a,h,h-b);assert sum(D)==n
  S.add(min(D,D[1:]+D[:1],D[2:]+D[:2]))
 K=list(combinations_with_replacement(sorted(S),3))
 Path(f'KEYS24-{label}-nonzero.txt').write_text(''.join(' '.join(str(v) for t in k for v in t)+'\n' for k in K))
 print(label,len(S),len(K))
