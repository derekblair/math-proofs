from math import comb
from fractions import Fraction as F
def ai(b): return (18*b-17)//7
def few(b,l): return (3*(b+l))//2-2
expected=[213,17,63,113,167,225,287,353]
rec=[]
for b in range(18,26):
 t,u=(7,21) if b==18 else (b-16,31)
 assert few(b,t)<=2*b-1
 r=[]
 for m in range(2*b-1,ai(b)):
  q=4*b-2;D=q*m-comb(q,2);x=m-b+1
  assert q-1-m>=b+1
  r.append(x*2*(m-u-t+1)-D)
 rec.append(min(r))
assert rec==expected,rec
print("FIXED-TRIM",rec)
checks=[0,0]
for b in range(3,501):
 t0=19*b//40;q=4*b-2
 assert 1<=t0<=b-2
 for m in range(2*b-1,ai(b)):
  x=m-b+1;D=q*m-comb(q,2)
  assert q-1-m>=b+1 and m<q
  # First nonfit by the floor formula at the same m: l=min integer s.t. few>m.
  for l in (2,t0):    # Endpoint stress; the near-boundary l=t0 dominates this low tier.
   if not 2<=l<=t0 or m>=few(b,l):continue
   t=l-1; u=few(b-t,l)
   assert u<=m and x*(m-u)>D
   checks[0]+=1
  l=t0+1
  if l<=b-1:
   t=t0; u=ai(b-t)
   assert u<=m and x*2*(m-u-t+1)>D
   checks[1]+=1
print("SYMBOLIC-GUARD-INTEGER-STRESS",checks)
# Verify all coefficients of the exact rational square identities.
for b in range(3,101):
 C=F(113,20)*b-F(26,7)
 assert 8*(2*b-1)**2-C*C == F(31,400)*b*b+F(349,35)*b-F(284,49)>0
 V=F(97,80)*b-2
 assert V*V-(F(9,2)*b-F(3,2))*V+(2*b-1)**2 == F(89,6400)*b*b+F(63,32)*b+2>0
print("SUMNER-LONE-INWARD-UNBOUNDED-PROTECTED-AUDIT-PASS")
