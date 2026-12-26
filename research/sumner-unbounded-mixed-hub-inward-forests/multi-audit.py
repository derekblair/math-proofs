from fractions import Fraction as F
from math import comb

def ai(b): return (18*b-17)//7
def few(b,l): return 3*(b+l)//2-2
def ceil_3s_2(s): return (3*s+1)//2
def audit(bound):
 seen=[0,0]
 margin=[None,None]
 for b in range(3,bound+1):
  T=19*b//40; A=ai(b)
  assert 1<=T<=b-2
  # t and U are independent of ell within each case, except low-leaf t;
  # the low U is constant and the largest low ell is hardest for direct-fit.
  for s in range(0,2*b):
   n=2*b+1+ceil_3s_2(s)
   Q=2*n-2*(s+1)-2
   q0=4*b-2; u=Q-q0
   assert u>=s
   for m in range(n-(s+1)-1,A):
    x0=m-b+1; x=x0-s
    Dt=Q*m-comb(Q,2)
    D0=q0*m-comb(q0,2)
    assert x>0 and m>=2*b-1 and Q-1-m>=b+s+1
    kinds=[]
    if T>=2 and m<few(b,T):kinds.append((0,m-few(b-(T-1),T)))
    kinds.append((1,2*(m-ai(b-T)+1-T)))
    for k,W in kinds:
     val=x*W-Dt
     assert val == x0*W-D0 + u*(q0-m) + u*(u-1)//2 - s*W, (b,s,m,k)
     assert val>0,(b,s,m,k)
     seen[k]+=1
     margin[k]=val if margin[k] is None else min(margin[k],val)
 for b in range(3,bound+1):
  C=F(113,20)*b-F(26,7)
  L=F(9,140)*b+F(11,14)
  G=(8*(2*b-1)**2-C*C)/8
  assert G-L*L/2 == F(239,31360)*b*b+F(293,245)*b-F(405,392)>0
 return seen,margin
print('STRESS',audit(180))
print('SUMNER-MIXED-HUB-OUTWARD-SLOPE-THREE-HALVES-AUDIT-PASS')
