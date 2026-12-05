from itertools import product
from math import gcd
from sympy import divisors, factorint
from pathlib import Path
p=Path(__file__).with_name('normalized_fast.py')
exec(p.read_text().split('rng=Random(33)')[0])
def full(n):
 return all(v>=3 for v in factorint(n).values())
def solve(A,D,X):
 best=None
 for g in divisors(D):
  d=D//g
  M=A*d*d
  Y=X//(g*g)
  if M>=Y:continue
  ps=list(factorint(g))
  for offsets in product(range(3),repeat=len(ps)):
   C0=1
   for p,r in zip(ps,offsets):C0*=p**r
   if C0>Y:continue
   for e in (3,4,5):
    lists=[range(1,iroot(Y//C0,j)+1) for j in (3,4,5) if j!=e]
    for fixed in product(*lists):
     C=C0
     for j,a in zip((j for j in (3,4,5) if j!=e),fixed):C*=a**j
     L=iroot(Y//C,e)
     if L<max(fixed) or gcd(C,d)!=1:continue
     candidates=row(C,M,L,e,[0]) if e in (3,4) else oracle(C,M,L,e)
     for u,t in candidates:
      if t*g>0 and g*g*(M+t*t)<=X and gcd(t,d)==1 and full(g*g*(M+t*t)):
       best=min(best,g*t) if best is not None else g*t
 return best
k=0; hits=0
for A in (1,2,3,5,6,7,10,11,13,14,15,23,30):
 for D in range(1,9):
  for X in (83,287,3000):
   expect=next((t for t in range(1,1+isqrt(max(0,X-A*D*D))) if full(t*t+A*D*D)),None)
   actual=solve(A,D,X)
   assert actual==expect,(A,D,X,expect,actual)
   k+=1;hits+=expect is not None
print(k,'end-to-end controls (',hits,'positive )')
