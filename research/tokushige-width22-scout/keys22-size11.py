from pathlib import Path
from itertools import product,combinations_with_replacement
T=[t for t in product(range(12),repeat=3) if sum(t)==22 and t.count(11)<2]
mom=lambda t:(t[1]+2*t[2])%3
U=[t for t in T if mom(t)==0]
print("ordered margins",len(T),"normalized",len(U))
for w in range(10,5,-1):
 anchor=(11-w,11,w)
 S=set()
 for J,G in product(U,T):
  if (mom(J)-mom(G)-mom(anchor))%3:continue
  a,b,c=(G[i]-J[i] for i in range(3));n=w-11
  assert (n+b-a)%3==0
  h=(n+b-a)//3;D=(h+a,h,h-b)
  assert sum(D)==n and all(D[(i+2)%3]-D[i]==G[(i+2)%3]-J[(i+2)%3] for i in range(3))
  S.add(min(D,D[1:]+D[:1],D[2:]+D[:2]))
 K=list(combinations_with_replacement(sorted(S),3))
 Path(f'KEYS-11x{w}.txt').write_text(''.join(' '.join(str(v) for t in k for v in t)+'\n' for k in K))
 print(w,len(S),len(K))
