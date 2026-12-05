from math import gcd
from geometry import root
from sympy import primerange
for X in (7,82,1000,16384,100000,500000):
 selected=set()
 for a in range(1,1+root(X,3)):
  for b in range(1,1+root(X//a**3,4)):
   for c in range(1,1+root(X//(a**3*b**4),5)):
    selected.add(a**3*b**4*c**5)
 P=1
 for p in primerange(2,1+root(X,7)):P*=p
 def full(n):
  g=gcd(n,P)
  if n%g**3:return False
  while (h:=gcd(n,g))>1:n//=h
  return any(root(n,j)**j==n for j in (3,4,5,6))
 assert all(full(n)==(n in selected) for n in range(1,X+1))
 pairs=sorted(n for n in selected if n<X and full(n+1))
 assert pairs==sorted(n for n in selected if n+1 in selected)
 print('literal',X,len(selected),len(pairs))
scale=195;n=0;top=0
for a in range(2*scale//3+1):
 for f in range(2*scale//9+1):
  for g in range(f,(2*scale-3*a-5*f)//4+1):
   m,k=a+f+g,f+g
   # Per dispatcher exponents multiplied by 30*scale
   actual=min(15*m,30*k,10*(m+2*f),6*(m+k+3*f)+max(0,30*g-6*scale))
   assert actual<=30*scale*10//39
   top=max(top,actual);n+=1
print('LP weighted profiles',n,'with a close-to-worst grid objective',top,'/',30*scale)
