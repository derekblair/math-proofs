from sympy import Matrix, Rational as F, binomial
from itertools import product
checks=0;normal=0
for p,q,I,J in ((3,4,2,4),(3,5,2,4),(3,4,3,3),(3,5,3,3)):
 for h in (F(1,8),F(1,7),F(1,6)):
  mons=list(product(range(I+1),range(J+1)));r=len(mons)
  order=sorted((h*u+v,u,v) for v in range(I+1) for u in range(28))
  basis=[];weights=[];earlier=[]
  def coeff(u,v):
   return Matrix([binomial(i,v)*binomial(j-F(q,p)*(i-v),u) for i,j in mons])
  for w,u,v in order:
   z=coeff(u,v)
   if Matrix.hstack(*basis,z).rank()==len(basis)+1:
    basis.append(z);weights.append((w,u,v));normal+=v>0
    if len(basis)==r:break
   else:earlier.append((w,z))
  P=Matrix.hstack(*basis)
  assert P.rows==P.cols==r and P.det()!=0
  Pinv=P.inv()
  for w,z in earlier:
   coords=Pinv*z
   assert all(a==0 for a,(w1,_,_) in zip(coords,weights) if w1>w)
  for M in (20,40,80,160):
   N=M**int(1/h)
   s=(1+F(1,M*p))**p
   f=(1+F(1,M*p))**(-q)
   for e in (F(0), F(1,N),F(-1,N)):
    coords=Pinv*Matrix([s**j*(f+e)**i for i,j in mons])
    assert all(abs(a)*M**u*N**v<1200 for a,(_,u,v) in zip(coords,weights))
    checks+=1
print(checks,'exact weighted jet controls;',normal,'selected normal-direction Taylor columns across 12 bases')
