from geometry import F,gcd,lcm,root,rfloor,binom,box,conv,S,x
import random
from lll_fraction import lll
def geom(a,b,c,d,k1,k2,p,q):
 A,B,C,D=map(box,(a,b,c,d));n=k1*a**p*b**q
 assert n-k2*c**p*d**q==1
 s=F(b*D,d*B);t=F(a*C,c*A)
 la=F(k2*D**q*C**p,k1*B**q*A**p)
 J=16*(1+root(A*C*(B*D)**2,5));H=F(1,J)
 j=int(s*J);s0=F(2*j+1,2*J)
 Q=1000*J**6
 f=rfloor(la*s0**(-q),p,Q)
 exps=[F(j,1)-F(q*i,p) for i in (0,1) for j in (0,1,2)]
 P=S.Matrix([[f**i*s0**j*binom(exps[3*i+j],k)/s0**k for k in range(6)] for i in (0,1) for j in (0,1,2)])
 scales=[A**i*C**(1-i)*B**j*D**(2-j) for i in (0,1) for j in (0,1,2)]
 Z=S.diag(*[1/H**k for k in range(6)])*P.inv()*S.diag(*[F(1,w) for w in scales])
 L=lcm(*[int(z.q) for z in Z])
 basis,T=map(S.Matrix,lll((Z.T*L).tolist()))
 coeff=T.T.inv()[5,:]
 ww=S.Matrix([a**i*c**(1-i)*b**j*d**(2-j) for i in (0,1) for j in (0,1,2)])
 assert (coeff*ww)[0]==0
 W=S.GramSchmidt([S.Matrix(list(basis.row(j))) for j in range(6)])
 assert (W[5].dot(W[5])) > (Z*ww).dot(Z*ww)*L*L
 co=[F(coeff[0,i])*w for i,w in enumerate(scales)]
 co=[v/max(map(abs,co)) for v in co]
 l=rfloor(la,p,100*n*n)
 P0=sum(co[j+3*i]*l**i*x**(p*j+q*(1-i)) for i in (0,1) for j in (0,1,2))
 eps=F(20,n)
 pol=S.Poly((P0-eps*x**q)*(P0+eps*x**q),x)
 candidates=[]
 roots=pol.intervals(eps=S.Rational(1,n*n),inf=S.Rational(1,2),sup=S.Rational(2))
 left=F(1,2)
 for (u,v),_ in roots+[((S.Rational(2),S.Rational(2)),1)]:
  u,v=F(u),F(v)
  if left<u and pol.eval((left+u)/2)<=0:
   lo,hi=left**p,u**p
   if lo<=s<=hi:candidates.append((lo,hi))
  if u**p<=s<=v**p:candidates.append((u**p,v**p))
  left=v
 assert candidates
 assert any(F(b,d) in set(conv(F(B,D)*(lo+hi)/2)) for lo,hi in candidates)
rng=random.Random(9391)
count=0
for order in ((3,4),(3,5)):
 for bits in (4,7,11,17,22):
  found=0
  while found<6:
   a,b,c,d=[rng.randrange(1<<(bits-1),1<<bits) for _ in range(4)]
   p,q=order
   n1=a**p*b**q;n2=c**p*d**q
   if gcd(n1,n2)>1:continue
   k1=pow(n1,-1,n2);k2=(k1*n1-1)//n2
   geom(a,b,c,d,k1,k2,p,q);count+=1;found+=1
print(count,'planted gap-1 rank-six arbitrary-coefficient tensor and algebraic/CF recovery cases')
