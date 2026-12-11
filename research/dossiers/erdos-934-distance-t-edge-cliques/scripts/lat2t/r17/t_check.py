# My own check of the T(v) <= 4A(v) step in R8.3 (Step 2), done without agy's S_F2 credit.
# agy's per-vertex credit q*(y_k - 1/2) can over-credit edges whose other endpoint has k <= 2 (or lies in R_4),
# so this checks whether q <= 4*c_tot holds with no credit at all.
from fractions import Fraction as F
y=[F(0),F(1,10),F(1,4),F(1,2),F(3,4),F(9,10),F(1)]; g=F(5,8)
worst=None; fails=[]
for k in range(3,7):
  for m in range(0,k+1):
    for d in range(0,7-m):
      if k==3 and d==0: continue
      sg=F(k,2)+g*(k-m)-y[k]*(6-m); c=sg+y[k]*d+F(3,8)*(k-m); q=6-m-d
      if q>4*c: fails.append((k,m,d,q,c))
      r = (q/c) if c>0 else (None if q==0 else 'inf')
print("fails without credit:",fails)
# Also find the smallest M with q <= M*c_tot for all these types.
M=max((F(6-m-d)/(F(k,2)+g*(k-m)-y[k]*(6-m)+y[k]*d+F(3,8)*(k-m))) for k in range(3,7) for m in range(0,k+1) for d in range(0,7-m) if not(k==3 and d==0))
print("max q/c =",M,float(M))
