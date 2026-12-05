from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(182922)
def tri(R,A,B,u):
    return [u[c]*sum(z*A[a][c]*B[b][c] for (a,b),z in R.items()) for c in range(len(u))]
def solve(M):
 n=len(M)
 W=[[Q(x) for x in r]+[Q(int(i==j)) for j in range(n)] for i,r in enumerate(M)]
 for i in range(n):
    j=next(j for j in range(i,n) if W[j][i]);W[i],W[j]=W[j],W[i]
    z=W[i][i];W[i]=[a/z for a in W[i]]
    for j in range(n):
       if j==i:continue
       z=W[j][i];W[j]=[a-z*b for a,b in zip(W[j],W[i])]
 return [v[n:] for v in W]
counts=[0,0,0,0]
def rankf(R,A,B,c,cap):
 L=list(R);I=[];J=[];U=[[] for _ in L];V=[]
 def F(i,j):
    a,b=L[i]
    return A[a][j]*B[b][j]
 def norm(S,T):
    counts[0]+=1
    L0={(a,b):1 for i,(a,b) in enumerate(L) if i in S}
    AA=[[x*x for x in row] for row in A]
    BB=[[x*x for x in row] for row in B]
    u=[int(j in T) for j in range(c)]
    s=sum(tri(L0,AA,BB,u))
    for k in range(len(I)):
       E={L[i]:U[i][k] for i in S}
       s-=2*sum(tri(E,A,B,[V[k][j] if j in T else 0 for j in range(c)]))
    s+=sum(sum(U[i][a]*U[i][b] for i in S)*sum(V[a][j]*V[b][j] for j in T) for a in range(len(I)) for b in range(len(I)))
    z=sum((F(i,j)-sum(U[i][a]*V[a][j] for a in range(len(I))))**2 for i in S for j in T)
    assert s==z and s>=0
    return s
 while norm(range(len(L)),range(c)):
    if len(I)==cap:counts[1]+=1;return None
    n=range(len(L));m=range(c)
    while len(n)>1:
       a,b=n[:len(n)//2],n[len(n)//2:]
       n=a if norm(a,m) else b
    while len(m)>1:
       a,b=m[:len(m)//2],m[len(m)//2:]
       m=a if norm(n,a) else b
    i,j=n[0],m[0];assert i not in I and j not in J
    I.append(i);J.append(j);counts[2]+=1
    M=solve([[F(i,j) for j in J] for i in I])
    U=[[F(i,j) for j in J] for i in range(len(L))]
    V=[[sum(M[a][b]*F(I[b],j) for b in range(len(I))) for j in range(c)] for a in range(len(I))]
 return U,V
G=list((i,j) for i in range(5) for j in range(i+1,5))
def counter(n,E,un,cap):
 R={(a,b):E[0,1][a][b] for a in range(n[0]) for b in range(n[1]) if E[0,1][a][b]}
 fc=rankf(R,E[0,2],E[1,2],n[2],cap);fd=rankf(R,E[0,3],E[1,3],n[3],cap)
 if fc is None or fd is None:return None
 uc,vc=fc;ud,vd=fd;ans=0
 for i,v in enumerate(vc):
  for j,w in enumerate(vd):
   m={key:z*uc[k][i]*ud[k][j]*un[0][key[0]]*un[1][key[1]] for k,(key,z) in enumerate(R.items())}
   e=tri(m,E[0,4],E[1,4],un[4])
   yz={(a,b):E[2,3][a][b]*un[2][a]*un[3][b]*v[a]*w[b] for a in range(n[2]) for b in range(n[3])}
   ans+=sum(tri(yz,E[2,4],E[3,4],e))
 return ans
def brute(n,E,U):
 out=0
 for x in product(*(range(t) for t in n)):
  u=1
  for a in range(5):u*=U[a][x[a]]
  for a,b in G:u*=E[a,b][x[a]][x[b]]
  out+=u
 return out
nonzero=0
for z in range(230):
 n=[rng.randrange(1,5) for _ in range(5)]
 E={(i,j):[[rng.randrange(-2,3) for _ in range(n[j])] for _ in range(n[i])] for i,j in G}
 U=[[rng.randrange(-2,3) for _ in range(t)] for t in n]
 if z%5==0:
  # Inject rank-one products with arbitrary variation across right-label coordinate.
  for X in (2,3):
   l=[rng.choice((-2,-1,1,2)) for _ in range(n[X])]
   E[0,X]=[l[:] for _ in range(n[0])]
   E[1,X]=[[1/Q(k) for k in l] for _ in range(n[1])]
 expect=brute(n,E,U); got=counter(n,E,U,4)
 assert got==expect;nonzero+=bool(got)
 small=counter(n,E,U,1)
 if small is not None:assert small==expect
assert counts[1]>0 and nonzero>0
print(dict(signedFixtures=230,nonzeroAnswers=nonzero,exactRestrictedNorms=counts[0],rankCapRejects=counts[1],pivots=counts[2]))
