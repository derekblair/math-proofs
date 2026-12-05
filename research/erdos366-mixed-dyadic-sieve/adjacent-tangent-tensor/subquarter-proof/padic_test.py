from itertools import product
from sympy import Matrix, Poly, symbols, resultant
from sympy.matrices.normalforms import hermite_normal_form
from lll_fraction import lll
x,y=symbols('x y')
B,p,K=45,23,2
fixtures=[y-x**3,y*y-x**3+2,y*y-x**3,y**3-x*x+2,x**3-y*y-1]
cover=0;classes=0;tests=0;sing=0
def PAD(F,pts,swap):
 global cover,classes,tests
 if swap:F=F.xreplace({x:y,y:x})
 pol=Poly(F,x,y); data=[(i,j,int(c)) for (i,j),c in pol.terms()]
 mons=[(i,d-i) for d in range(K+1) for i in range(d+1)]
 n=len(mons);Q=p**n
 Fy=Poly(F.diff(y),x,y)
 for (a,b),ls in pts.items():
  b0=b
  for j in range(1,n):
   q=p**j
   err=int(pol.eval({x:a,y:b0}))//q
   der=pow(int(Fy.eval({x:a,y:b0}))%p,-1,p)
   b0+=q*((-err*der)%p)
  g=[b0]+[0]*(n-1); xx=[a,1]+[0]*(n-2)
  def mul(s,t):
   return [sum(s[j]*t[i-j] for j in range(i+1))%Q for i in range(n)]
  def pw(a,e):
   b=[1]+[0]*(n-1)
   for _ in range(e):b=mul(b,a)
   return b
  def error():
   out=[0]*n
   for i,j,c in data:
    for k,u in enumerate(mul(pw(xx,i),pw(g,j))):out[k]=(out[k]+c*u)%Q
   return out
  inv=pow(int(Fy.eval({x:a,y:b0}))%Q,-1,Q)
  assert error()[0]==0
  for j in range(1,n):
   g[j]=-error()[j]*inv%Q
  assert not any(error())
  for k in (-3,-1,0,1,3):
   X=a+p*k;Y=sum(c*(p*k)**i for i,c in enumerate(g))%Q
   assert int(pol.eval({x:X,y:Y}))%Q==0
   tests+=1
  polys=[mul(pw(xx,i),pw(g,j)) for i,j in mons]
  generators=Matrix(n,2*n,lambda i,j: p**j*polys[i][j] if j<n else Q*int(i==j-n))
  H=hermite_normal_form(generators)
  assert abs(H.det())>=p**(n*(n-1)//2)
  E=Matrix.diag(*[B**(K-i-j) for i,j in mons])
  BB,U=map(Matrix,lll((E*H).T.tolist()))
  annih=(H*U.T).inv()[n-1,:]
  G=sum(annih[i]*x**u*y**v for i,(u,v) in enumerate(mons))
  assert resultant(F,G,y)!=0
  for X,Y in ls:
   assert Poly(G,x,y).eval({x:X,y:Y})==0,(F,G,X,Y)
   cover+=1
  classes+=1
for F in fixtures:
 pol=Poly(F,x,y); dx=Poly(F.diff(x),x,y);dy=Poly(F.diff(y),x,y)
 buckets=[{},{}]
 for X,Y in product(range(-B,B+1),repeat=2):
  if pol.eval({x:X,y:Y}):continue
  if int(dy.eval({x:X,y:Y}))%p:
   buckets[0].setdefault((X%p,Y%p),[]).append((X,Y))
  elif int(dx.eval({x:X,y:Y}))%p:
   buckets[1].setdefault((Y%p,X%p),[]).append((Y,X))
  else:
   assert not dx.eval({x:X,y:Y}) and not dy.eval({x:X,y:Y})
   sing+=1
 for k in range(2):
  PAD(F,buckets[k],k)
print(classes,'smooth residue HNF/LLL cases;',cover,'oracle points covered;',tests,'exact p-adic jet evaluations;',sing,'separate affine singularities')
