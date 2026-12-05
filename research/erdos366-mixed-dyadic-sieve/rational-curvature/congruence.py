from math import gcd
from sympy.ntheory import factorint
from sympy.ntheory.modular import crt
from itertools import product
def roots(M,C):
 factors=factorint(C)
 moduli=[]; lists=[]
 for p,a in factors.items():
  if M%p==0:
   assert M%(p*p)!=0
   if a>1:return []
   loc=[0]
  else:
   loc=[x for x in range(p) if (x*x+M)%p==0]
   q=p
   for _ in range(1,a):
    loc=[x+j*q for x in loc for j in range(p) if ((x+j*q)**2+M)%(q*p)==0]
    q*=p
   assert len(loc)<=4
  moduli.append(p**a);lists.append(loc)
 if not moduli:return [0]
 return sorted(int(crt(moduli,z)[0]) for z in product(*lists))
count=0
for C in range(1,251):
 for M in range(1,101):
  if any(M%(p*p)==0 for p in factorint(C)):continue
  assert roots(M,C)==[r for r in range(C) if (r*r+M)%C==0],(M,C)
  count+=1
print(count,'full-modulus root and CRT controls')
