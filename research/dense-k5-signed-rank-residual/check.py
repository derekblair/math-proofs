from fractions import Fraction as F
from itertools import permutations,product
from collections import Counter
from math import prod, factorial
import random
R=random.Random(3482981)
pairs=[(i,j) for i in range(5) for j in range(i+1,5)]

def W(x,y,z):
 x,y,z=sorted((x,y,z),reverse=True)
 return x+y if z*(x+y)<=x*y else (x*y+x*z+y*z)**2/(4*x*y*z)
for i in range(512):
 rho=F(i,512);delta=1-rho
 g=W(2,1+rho,F(1))
 assert g==3+rho+(1-rho)**2/(8*(1+rho))
 assert F(25,8)<=g<=4-F(7,8)*delta<4
theta=2-4/F('2.001367')
assert F('.001366')<theta<F('.001367')
print('512 rational rectangular substitutions; residual sparsity gap',theta)

def parts(a):
 if len(a)==5:yield a;return
 for x in range(max(a)+2):yield from parts(a+(x,))

def lab(E,dom,N,injective=False):
 return sum(prod(E[i,j][v[i]][v[j]] for i,j in pairs)
            for v in product(*dom) if not injective or len(set(v))==5)

def correction(E,dom):
 ans=0
 for a in parts((0,)):
  b=1+max(a)
  if b==5:continue
  sizes=Counter(a)
  mu=prod((-1)**(z-1)*factorial(z-1) for z in sizes.values())
  Ds=[set.intersection(*(set(dom[i]) for i in range(5) if a[i]==j)) for j in range(b)]
  ans+=mu*sum(prod(E[i,j][x[a[i]]][x[a[j]]] for i,j in pairs) for x in product(*Ds))
 return ans

def rank_sum(E,dom,k,U,V):
 i,j=pairs[k];c,d,e=[v for v in range(5) if v not in (i,j)]
 r=len(U[0])
 def w(a,b,A,B):return E[a,b][A][B] if a<b else E[b,a][B][A]
 # Build two explicit rectangles and multiply by a literal independent loop.
 cds=list(product(dom[c],dom[d]));ers=list(product(dom[e],range(r)))
 def matrix(anchor,H):
  X=[[w(anchor,c,s,x)*w(anchor,d,s,y) for s in dom[anchor]] for x,y in cds]
  Y=[[H[s][l]*w(anchor,e,s,z) for z,l in ers] for s in dom[anchor]]
  return [[sum(row[h]*Y[h][j] for h in range(len(Y))) for j in range(len(ers))] for row in X]
 P,Q=matrix(i,U),matrix(j,V)
 return sum(P[u][v]*Q[u][v]*w(c,d,x,y)*w(c,e,x,z)*w(d,e,y,z)
            for u,(x,y) in enumerate(cds) for v,(z,_) in enumerate(ers))

def random_mat(n,m):
 return [[R.randint(-3,3) for _ in range(m)] for _ in range(n)]

def from_rank(U,V):
 return [[sum(x*y for x,y in zip(u,v)) for v in V] for u in U]

a_count=0
for r0 in range(70):
 n=3+r0%4;r=1+r0%3;k=r0%10
 E={p:random_mat(n,n) for p in pairs}
 U,V=random_mat(n,r),random_mat(n,r);E[pairs[k]]=from_rank(U,V)
 D=[[v for v in range(n) if R.random()<.89] for _ in range(5)]
 H=rank_sum(E,D,k,U,V)
 assert H==lab(E,D,n)
 assert H+correction(E,D)==lab(E,D,n,True)
 a_count+=1
print(a_count,'signed rank edge controls, independent asymmetry and partition correction')

totals=Counter()
for rep in range(90):
 n=5+rep%3;r=1+rep%3
 U=random_mat(n,r);L=from_rank(U,U)
 z=set(range(rep%3))
 color={v:R.randrange(4) for v in range(n)}
 S=random_mat(n,n)
 for i in range(n):
  for j in range(i+1,n):
   if i not in z and j not in z and color[i]==color[j]:S[i][j]=0
   S[j][i]=S[i][j]
 A=[[L[i][j]+S[i][j] if i!=j else 0 for j in range(n)] for i in range(n)]
 D=[list(range(n))]*5
 s0=lab(dict.fromkeys(pairs,S),D,n,True)
 s1=sum(lab(dict.fromkeys(pairs,S),[[x for x in range(n) if ((x not in z) if i<h else (x in z) if i==h else True)] for i in range(5)],n,True) for h in range(5))
 assert s0==s1
 totals[len(z)]+=bool(s0)
 out=s0
 for k in range(10):
  E={p:(S if i<k else L if i==k else A) for i,p in enumerate(pairs)}
  out+=rank_sum(E,D,k,U,U)+correction(E,D)
 assert out==lab(dict.fromkeys(pairs,A),D,n,True)
print('90 same-host integer decompositions (nonzero residual diagonals allowed), nonzero all-S tests by modulator size',dict(totals))
assert totals[0]==0 and totals[1]+totals[2]>10
