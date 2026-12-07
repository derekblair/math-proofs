from fractions import Fraction as F
from math import gcd,lcm,ceil
import random
import sympy as S
x=S.Symbol('x')
def root(n,k):
 l,h=0,1
 while h**k<=n:h*=2
 while h-l>1:
  m=(l+h)//2
  if m**k<=n:l=m
  else:h=m
 return l
def rfloor(v,k,Q):
 return F(root(v.numerator*Q**k//v.denominator,k),Q)
def binom(r,j):
 v=F(1)
 for i in range(j): v*=F(r-i,i+1)
 return v
def box(v):return 1<<(v.bit_length()-1)
def conv(q):
 a,b=q.numerator,q.denominator
 p0,p1,d0,d1=0,1,1,0
 while b:
  e=a//b; a,b=b,a%b
  p0,p1,d0,d1=p1,e*p1+p0,d1,e*d1+d0
  yield F(p1,d1)
def geom(a,b,c,d,k1,k2,p,q):
 A,B,C,D=map(box,(a,b,c,d))
 n=k1*a**p*b**q
 assert n-k2*c**p*d**q==1
 s=F(b*D,d*B);t=F(a*C,c*A)
 la=F(k2*D**q*C**p,k1*B**q*A**p)
 J=16*(1+root(A*B*C*D,3))
 H=F(1,J)
 j=int(s*J);s0=F(2*j+1,2*J)
 Q=1000*J**4
 f=rfloor(la*s0**(-q),p,Q)
 P=S.Matrix([[1,0,0,0],[s0,1,0,0],
  [f*binom(F(-q,p),j)/s0**j for j in range(4)],
  [f*s0*binom(1-F(q,p),j)/s0**j for j in range(4)]])
 Z=S.diag(1,1/H,1/H**2,1/H**3)*P.inv()*S.diag(*[F(1,w) for w in (C*D,C*B,A*D,A*B)])
 L=lcm(*[int(z.q) for z in Z])
 basis,T=(Z.T*L).lll_transform()
 coeff=T.T.inv()[3,:]
 ww=S.Matrix([c*d,c*b,a*d,a*b])
 assert (coeff*ww)[0]==0
 W=S.GramSchmidt([S.Matrix(list(basis.row(j))) for j in range(4)])
 assert (W[3].dot(W[3])) > (Z*ww).dot(Z*ww)*L*L
 # Exact candidate recovery through interval isolation with rational lambda approximation.
 co=[F(coeff[0,i])*w for i,w in enumerate((C*D,C*B,A*D,A*B))]
 co=[v/max(map(abs,co)) for v in co]
 l=rfloor(la,p,100*n*n)
 P0=co[0]*x**q+co[1]*x**(p+q)+l*co[2]+l*co[3]*x**p
 eps=F(12,n)
 pol=S.Poly((P0-eps*x**q)*(P0+eps*x**q),x)
 candidates=[]
 roots=pol.intervals(eps=S.Rational(1,n*n),inf=S.Rational(1,2),sup=S.Rational(2))
 left=F(1,2)
 for (u,v),_ in roots+[((S.Rational(2),S.Rational(2)),1)]:
  u,v=F(u),F(v)
  if (left<u and pol.eval((left+u)/2)<=0):
   lo,hi=left**p,u**p
   if lo<=s<=hi: candidates.append((lo,hi))
  if u**p<=s<=v**p:candidates.append((u**p,v**p))
  left=v
 assert candidates
 assert any(F(b,d) in set(conv(F(B,D)*(lo+hi)/2)) for lo,hi in candidates)
 return j
if __name__=="__main__":
 rng=random.Random(318)
 count=0
 for order in ((3,4),(4,3)):
  for bits in (8,11,15,20,28):
   found=0
   while found<10:
    a,b,c,d=[rng.randrange(1<<(bits-1),1<<bits) for _ in range(4)]
    p,q=order
    n1=a**p*b**q;n2=c**p*d**q
    if gcd(n1,n2)>1:continue
    k1=pow(n1,-1,n2);k2=(k1*n1-1)//n2
    geom(a,b,c,d,k1,k2,p,q);count+=1;found+=1
 print(count,'planted gap-1 arbitrary-coefficient tensor annihilation and algebraic/CF recovery cases')
