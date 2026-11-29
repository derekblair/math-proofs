import json
from pathlib import Path
D=Path(__file__).resolve().parent
for (h,a,b,d),(end,*arms) in json.loads((D/'THETA.json').read_text()):
 assert h==a*d and 0<=b<a and len(arms)==3
 def norm(x,y):
  q,r=divmod(y,d); return ((x-q*b)%a,r)
 sites=set()
 for w in arms:
  assert len(w)==16 and set(w)<=set('012')
  z=[(0,(0,0))]
  x=y=0
  for i,c in enumerate(w):
   x+=(-1)**i*(c=='1'); y+=(-1)**i*(c=='2')
   z.append(((i+1)%2,norm(x,y)))
  assert [x,y]==end and len(set(z))==17
  assert not (sites & set(z[1:-1])); sites.update(z[1:-1])
 assert len(sites)==45
 print((a,b,d),'PASS; equal integral endpoint',end, 'with',len(sites),'disjoint interiors')
