from math import comb
from fractions import Fraction as F
def lam(t,k,v,j): return F(comb(v-j,t-j),comb(k-j,t-j))
def ints(t,k,v):
  # n_i, i=0..t-1 : blocks meeting fixed block in exactly i points (Steiner: <=t-1)
  # sum_i C(i,j) n_i = C(k,j)(lam_j-1), j=0..t-1 ; solve top-down
  n=[None]*t
  for i in range(t-1,-1,-1):
    rhs=comb(k,i)*(lam(t,k,v,i)-1)-sum(comb(m,i)*n[m] for m in range(i+1,t))
    n[i]=rhs
  return n
for k in range(4,40,2):
  t=k-1; v=2*k
  adm=all(lam(t,k,v,j).denominator==1 for j in range(t))
  n=ints(t,k,v)
  bad=[ (i,x) for i,x in enumerate(n) if x<0 or x.denominator!=1]
  print(k,'k+1 prime' if all((k+1)%d for d in range(2,k+1)) else '', 'adm',adm,'bad',bad[:3])
