import json
from pathlib import Path
D=Path(__file__).resolve().parent
J=json.loads((D/'THETA-ALL-MOD.json').read_text())
R=json.loads((D/'CANONICAL.json').read_text())
assert len(R)==33 and len(set(map(tuple,R)))==33
assert len(J)==27 and len(set(tuple(r[0]) for r in J))==27
assert {tuple(k) for k in R}-{tuple(r[0]) for r in J}=={(2,1,0,2),(4,2,0,2),(4,2,1,2),(5,5,1,1),(6,2,0,3),(7,7,2,1)}
for (h,a,b,d),(end,*arms) in J:
 assert [h,a,b,d] in R and a*d==h and 0<=b<a
 def v(s,x,y):return s*h+(x-(y//d)*b)%a+a*(y%d)
 L=len(arms[0]);assert L in (2,4,8,16) and all(len(w)==L for w in arms)
 assert len(arms)==3 and end!=0
 Z=set()
 for w in arms:
  assert set(w)<=set('012')
  s=x=y=0;A=[0]
  for c in w:
   t=(-1)**s;x+=t*(c=='1');y+=t*(c=='2');s=1-s;A.append(v(s,x,y))
  assert A[-1]==end and len(set(A))==L+1 and not Z&set(A[1:-1])
  Z.update(A[1:-1])
 print((a,b,d),L,'PASS')
