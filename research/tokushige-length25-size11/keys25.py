from pathlib import Path
from itertools import product,combinations_with_replacement
T=[t for t in product(range(12),repeat=3) if sum(t)==25 and t.count(11)<2 and (t[1]+2*t[2])%3==0]
assert len(T)==14
for label,K in [('11x10',(11,10,4)),('11x9',(9,5,11)),('11x8',(6,11,8)),('11x7',(11,7,7))]:
 h=(2 if label=="11x7" else K.index(min(K))); B=lambda v: K[(v+h)%3]
 t=B(2)-B(1)
 assert (B(1),B(2))==(11,int(label.split('x')[1]))
 S=set()
 for J,G in product(T,repeat=2):
  g=tuple(G[(v-h)%3] for v in range(3))
  a,b,c=(g[i]-J[i] for i in range(3))
  assert (t+b-a)%3==0
  u=(t+b-a)//3; V=(u+a,u,u-b); assert sum(V)==t
  S.add(min(V,V[1:]+V[:1],V[2:]+V[:2]))
 D=list(combinations_with_replacement(sorted(S),3))
 Path('KEYS25-'+label+'.txt').write_text(''.join(' '.join(str(x) for s in d for x in s)+'\n' for d in D))
 print(label,len(S),len(D))
