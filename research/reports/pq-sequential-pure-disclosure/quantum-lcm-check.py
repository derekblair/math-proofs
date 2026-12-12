from fractions import Fraction as F
from math import comb,sqrt
def compute(n,t,p):
 k=n-t;q=1-p
 h=[sum(comb(n,i)*q**i*p**(n-i) for i in range(j+1)) for j in range(n+1)]
 pi=[F(comb(k,j),2**k) for j in range(k+1)]
 xx=[F(0)]+[sum(pi[:j+1]) for j in range(k+1)]
 yy=[F(0)]+h[:k]+[F(1)]
 uu=[F(0)]+h[t:]
 def slope(i,j,ys):return (ys[j]-ys[i])/(xx[j]-xx[i])
 S=[]
 for i in range(k+2):
  while len(S)>1 and slope(S[-2],S[-1],yy)<=slope(S[-1],i,yy):
   S.pop()
  S.append(i)
 u=[F(0)]*(k+1)
 for a,b in zip(S,S[1:]):
  for j in range(a,b):u[j]=pi[j]*slope(a,b,yy)
 assert all(yy[j]<=sum(u[:j])<=uu[j] for j in range(k+2))
 assert (u==pi)==(p**n<=F(1,2)**k)
 if n==2 and t==1:
  assert u[0]==max(F(1,2),p*p)
 return u,pi
count=0
for n in range(1,16):
 for t in range(n+1):
  for den in (2,7,17):
   for num in range((den+1)//2,den+1):
    compute(n,t,F(num,den)); count+=1
print('exact rational majorant fixtures:',count)
u,pi=compute(6,2,F(3,4));print(u, sum(sqrt(x*y) for x,y in zip(u,pi))**2)
