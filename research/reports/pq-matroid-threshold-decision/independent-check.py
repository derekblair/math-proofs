from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
def ln_bounds(p,L):
 a=(1-p)/(1+p)
 v=2*sum(a**(2*j+1)/(2*j+1) for j in range(L))
 return v,v+Q(2,3**(2*L+1))/Q(8,9)
def approx(p,n,b):
 bits=n*b+3+n.bit_length()+1
 L=bits+2
 _,num=ln_bounds(p,L); den,_=ln_bounds(Q(1,2),L)
 x=num/den; m=1<<bits
 return Q(-((-x.numerator*m)//x.denominator),m)
n,b=4,4
P=[Q(1,2),Q(8,15),Q(5,8),Q(7,10),Q(3,4),Q(12,13),Q(1)]
U={p:approx(p,n,b) for p in P}
def r(B):return min(1,len(B&{0,1}))+min(1,len(B&{2,3}))
for p in product(P,repeat=n):
 for B0 in product(range(2),repeat=n):
  B={i for i,v in enumerate(B0) if v}
  R=2**(2-r(B))*prod(p[i] for i in range(n) if i not in B)
  h=r(B)-2+sum(U[p[i]] for i in range(n) if i not in B)
  assert ((R>1)==(h<0))
print('exact rational brackets and threshold signs passed on',len(P)**n*2**n,'fixtures')
