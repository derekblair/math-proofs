from geometry import F,gcd,conv
from math import ceil,floor
from random import Random
r=Random(304)
tested=0; positive=0
for _ in range(200):
 B=r.randrange(5,30); D=r.randrange(5,30)
 lo=F(r.randrange(50,199),100);hi=min(F(2),lo+F(r.randrange(1,7),1000))
 J=1+ceil((hi-lo)*16*B*D);out=set()
 for i in range(J):
  z=lo+(hi-lo)*F(2*i+1,2*J)
  for q in conv(z*F(B,D)):
   a,n=q.numerator,q.denominator
   if B<=a<2*B and D<=n<2*D and lo<=q*F(D,B)<=hi:out.add(q)
 expected={F(b,d) for b in range(B,2*B) for d in range(D,2*D) if gcd(b,d)==1 and lo<=F(b*D,d*B)<=hi}
 assert out==expected,(B,D,lo,hi,out,expected)
 tested+=1;positive+=len(expected)
print(tested,'Farey split controls with',positive,'rational recoveries')
