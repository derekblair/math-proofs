import json
from collections import Counter
sol=json.load(open('c9-local-status.log'))['survivors']
p=lambda d:(d-5)*(d-6)//2
out=[]
for s in sol:
 V=s['V'];D=s['D'];A=s['A'];n=len(V); mw=692-2*s['a'];sp=[v.bit_count()%2 for v in V]
 for F in range(1<<n):
  fn=[d if not(F>>i&1) else 8-d for i,d in enumerate(D)]
  for i,j,a in A:
   if F>>i&1:fn[j]+=(1-2*a)*(1-2*(F>>j&1))
   if F>>j&1:fn[i]+=(1-2*a)*(1-2*(F>>i&1))
  # objective change: individual gains with correction for edges internal to the flip set
  mm=mw+sum(8-2*d for i,d in enumerate(D) if F>>i&1)+2*sum(2*a-1 for i,j,a in A if F>>i&1 and F>>j&1)
  assert mm<=682
  if any(sum(p(d) for i,d in enumerate(fn) if sp[i]==k)>(2048-3*mm)//2 for k in [0,1]):break
 else:out.append(s)
assert (len(sol),len(out))==(206,56)
print('sharp gauge-visible',len(sol),len(out))
print(Counter(tuple(d for d in x['D']) for x in out).most_common(10))
open('c9-sharper-status.json','w').write(json.dumps(out))
