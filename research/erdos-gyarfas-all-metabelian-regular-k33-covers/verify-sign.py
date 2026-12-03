from itertools import product
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form
Z=(0,)*4
one=(1,Z,Z)
def plus(a,b,k=1):return tuple(x+k*y for x,y in zip(a,b))
def mul(x,y):
 e,v,f=x;k,w,g=y
 return e*k,plus(v,w,e),plus(f,g)
def inv(x):
 e,v,f=x
 return e,tuple(-e*a for a in v),tuple(-a for a in f)
def pivot(M,a,b):
 return [[mul(mul(mul(M[a][b],inv(M[i][b])),M[i][j]),inv(M[a][j]))
          for j in range(3)if j!=b]for i in range(3)if i!=a]
for signs in product((1,-1),repeat=4):
 if -1 not in signs:continue
 c=signs.index(-1)
 basis=list(zip(range(4),signs))
 X=[]
 for i,s in basis:
    f=tuple(int(i==j)for j in range(4))
    X.append((s,f if i!=c else Z,f))
 M=[[one,one,one],[one,X[0],X[1]],[one,X[2],X[3]]]
 rows=set()
 for a,b in product(range(3),repeat=2):
  Q=pivot(M,a,b)
  for x,y in [(Q[0][0],Q[1][1]),(Q[0][1],Q[1][0])]:
    if x[0]==y[0]==1:continue
    if x[0]==1:x,y=y,x
    v=y[1] if y[0]==1 else plus(y[1],x[1],-1)
    for f in (x[2],y[2]):
      u=tuple(x*v[j] for x in f for j in range(4)if j!=c)
      if any(u):rows.add(u)
 A=Matrix(sorted(rows));N=smith_normal_form(A,domain=ZZ)
 assert A.rank()==12
 assert [abs(N[i,i])for i in range(12)]==[1]*12
 print(''.join('1' if s<0 else '0' for s in signs), 'has 12 unit Smith invariants')
