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
 assert [n for n in H if n]!=[] and [n for n in H if n]==[3]
 sf=C[H.index(3)]
 assert sf==[(u if not s else 3 if d==3 else 0) for d,u,m,s,k in F]+[0]*(len(w)-len(F))
 f=-(sum(y.get(i,0)*b for i,b in enumerate(B))+sum(z.get(i,0)*x for i,x in enumerate(H)))/3
 chi=2*y[1]
 assert (f,chi)==({'T':(Q(74553,32059),Q(330122,32059)),
                  'N':(Q(335159212,88710529),Q(2887364662,266131587))}[objective])
 print(objective,"<=",f,"b -",chi,"chi;",len(w),"valid columns;",
       len(y),"equality multipliers/",len(z),"inequality multipliers")
 assert all(a[-1]==(-6 if i==1 else 0) for i,a in enumerate(A))
 assert all(c[-1]==0 for c in C)
 W=(0,0,0,0,0)
 for color in range(3):
  tail=tuple(int(i==color+1) for i in range(5))
  row=[r for r in A if tuple(r[-6:-1])==tail][-1]
  actual=row[len(F):len(F)+len(Y)]
  expected=[-hist[W] if z==color else 0 for z,hist in Y]
  assert actual==expected and min(actual)==-3
  assert actual.count(-1)>0
  assert row[-6+color+1]==1
  for i,face in enumerate(F):
   assert row[i]==(face[color+1] if face[0]>=9 else 0)
  # Synthetic long incidences: one all-wildcard vertex balances
  # three tail incidences of its own color; no other star used.
  i=next(i for i,v in enumerate(actual) if v==-3)
  synthetic=[0]*len(w)
  synthetic[len(F)+i]=1
  synthetic[-6+color+1]=3
  assert sum(c*v for c,v in zip(row,synthetic))==0
  assert any(row[i]>0 for i in range(len(F)))
print("all-color cap-free independent-family certificates replayed")
