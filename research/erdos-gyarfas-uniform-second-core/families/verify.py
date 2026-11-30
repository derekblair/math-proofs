from fractions import Fraction as Q
from pathlib import Path
import json
from model import build
D=12
cert=json.loads(Path(__file__).with_name('CERTIFICATES.json').read_text())
assert set(cert)=={'T','N'}
for objective in ('T','N'):
 F,Y,labels,A,B,C,H,w=build(D,objective)
 eq=cert[objective]['equalities']; iq=cert[objective]['inequalities']
 def indexed(data,length):
  result={}
  for i,num,den in data:
   assert type(i) is type(num) is type(den) is int
   assert 0<=i<length and den>0 and i not in result
   result[i]=Q(num,den)
  return result
 y=indexed(eq,len(A)); z=indexed(iq,len(C))
 assert all(v<=0 for v in z.values())
 rows=[(v,A[i]) for i,v in y.items()]+[(v,C[i]) for i,v in z.items()]
 assert all(sum(v*row[i] for v,row in rows)<=wi for i,wi in enumerate(w))
 # Row 0 has RHS 3b; row 3 has RHS b. In the generated model
 # Euler carries -6chi on the left; moving it to the right gives 6chi.
 assert B[:4]==[3,0,0,1] and all(n==0 for n in B[4:])
 assert all(n==0 for n in H)
 f=-sum(y.get(i,0)*b for i,b in enumerate(B))/3
 chi=2*y[1]
 assert (f,chi)==({'T':(Q(311,185),Q(144,17)),
                  'N':(Q(16407,4448),Q(31495,3336))}[objective])
 print(objective,"<=",f,"b -",chi,"chi;",len(w),"valid columns;",
       len(y),"equality multipliers/",len(z),"inequality multipliers")
 assert all(a[-1]==(-6 if i==1 else 0) for i,a in enumerate(A))
 assert all(c[-1]==0 for c in C)
print("cap-free independent-family certificates replayed")
