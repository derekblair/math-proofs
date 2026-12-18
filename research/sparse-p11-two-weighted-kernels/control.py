from itertools import product
from collections import defaultdict
from fractions import Fraction as F
from math import prod
import random
R=random.Random(479107)
B=F('1.440184');S=F('1.0186');d=F('.0093')
assert max(2-d,1+F('.98')+d,S+F('.972'),S-F('.66')+S*F(27,17))<F('1.991')
assert max(F('.55')+B,F('1.96'),F('1.9044'),F('1.93'),F('1.94'),F('1.7689'))<F('1.991')
print('exact worst exponents',2-d,F('.55')+B)

def e(n):return [[R.choice((-2,-1,0,0,1,2)) for _ in range(n)] for _ in range(n)]
def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
def full(n,E,k):
 return sum(prod(w[x[a]][x[b]] for a,b,w in E) for x in product(range(n),repeat=k))

def theta(n,cut):
 A,B,C=[[e(n) for _ in range(k)] for k in (3,3,4)]
 E=[(0,1,A[0]),(1,2,A[1]),(2,8,A[2]),(0,3,B[0]),(3,4,B[1]),(4,8,B[2]),
    (0,5,C[0]),(5,6,C[1]),(6,7,C[2]),(7,8,C[3])]
 ref=full(n,E,9); V=range(n)
 P,Q=defaultdict(lambda:defaultdict(int)),defaultdict(lambda:defaultdict(int))
 for h,a,b,c in product(V,repeat=4):
  z=A[0][h][a]*B[0][h][b]*C[0][h][c]
  if z:P[a][b,c]+=z
  z=A[2][a][h]*B[2][b][h]*C[3][c][h]
  if z:Q[a][b,c]+=z
 PH={x for x in P if len(P[x])>=cut};PL=set(P)-PH
 QH={x for x in Q if len(Q[x])>=cut};QL=set(Q)-QH
 T=mm(C[1],C[2])
 ans=sum(w*q*A[1][a][d]*B[1][b][z]*T[c][f] for a,d in product(PL,QL)
         for (b,c),w in P[a].items() for (z,f),q in Q[d].items())
 def rout(U,V,H,J,E,F,G,K):
  ans=0
  for a in H:
   M=defaultdict(int)
   for d in J:
    for k,v in V[d].items():M[k]+=E[a][d]*v
   X=[[U[a][b,c] for c in range(n)] for b in range(n)]
   Y=[[M[b,c] for c in range(n)] for b in range(n)]
   # Independent cycle scalar rather than using remaining pair table.
   ans+=full(n,[(0,1,X),(0,2,F),(1,3,G),(3,4,K),(2,4,Y)],5)
  return ans
 ans+=rout(P,Q,PH,set(Q),A[1],B[1],C[1],C[2])
 ans+=rout(Q,P,QH,PL,tr(A[1]),tr(B[1]),tr(C[2]),tr(C[1]))
 assert ans==ref

def tri(n):
 X,Y=e(n),e(n); A,B,C,D,E,F,G,H=[e(n) for i in range(8)]
 V=range(n)
 # independent weighted role assignment, hubs a,b,c (0,1,2), Z=3
 p=[(0,3,X),(1,3,Y),(0,4,A),(2,4,B),(0,5,C),(2,5,D),
    (1,6,E),(2,6,F),(1,7,G),(2,7,H)]
 ref=full(n,p,8)
 Q,P0,P1,S0,S1=[mm(M,tr(N)) for M,N in [(X,Y),(A,B),(C,D),(E,F),(G,H)]]
 # Both high endpoint dense, Z-high row aggregation, C-high row aggregation.
 core=sum(Q[a][b]*P0[a][c]*P1[a][c]*S0[b][c]*S1[b][c]
          for a,b,c in product(V,repeat=3))
 rZ=sum(sum(X[a][z]*P0[a][c]*P1[a][c] for a in V)*
        sum(Y[b][z]*S0[b][c]*S1[b][c] for b in V)
        for c,z in product(V,repeat=2))
 rC=sum(sum(sum(X[a][z]*P0[a][c]*P1[a][c] for a in V)*
           sum(Y[b][z]*S0[b][c]*S1[b][c] for b in V)
           for z in V) for c in V)
 assert core==rZ==rC==ref
 # Exactly one high endpoint: eliminate C after injecting its two unaries,
 # then join directly with B wedges.
 r1=0
 for a in V:
  W={(v,w):sum(P0[a][c]*P1[a][c]*F[c][v]*H[c][w] for c in V) for v,w in product(V,repeat=2)}
  r1+=sum(Q[a][b]*E[b][v]*G[b][w]*W[v,w] for b,v,w in product(V,repeat=3))
 assert r1==ref
 # All-low tuple triangle on synthetic two-coordinate axes. Test both
 # sparse-row and dense high row computation for each internal threshold.
 AX=list(product(V,repeat=2));N=len(AX)
 SZ=[[sum(A[a][x]*C[a][y]*X[a][z] for a in V) for z in V] for x,y in AX]
 TZ=[[sum(E[b][x]*G[b][y]*Y[b][z] for b in V) for z in V] for x,y in AX]
 RXY=[[sum(B[c][x]*D[c][y]*F[c][v]*H[c][w] for c in V) for v,w in AX] for x,y in AX]
 for cut in range(1,n+2):
  U=[i for i in range(N) if sum(bool(x) for x in SZ[i])>=cut]
  W=[i for i in range(N) if sum(bool(x) for x in TZ[i])>=cut]
  val=sum(RXY[i][j]*sum(x*y for x,y in zip(SZ[i],TZ[j])) for i,j in product(range(N),repeat=2)
          if i not in U or j not in W)
  for i in U:
   for j in W:val+=RXY[i][j]*sum(x*y for x,y in zip(SZ[i],TZ[j]))
  assert val==ref

for i in range(100):theta(2+i%2,1+i%8)
for i in range(100):tri(2+i%2)
print('100 signed theta and 100 signed doubled-triangle direct-factor controls')

# Literal quotient witnesses, independent arm geometry.
def graph(word):
 adj=defaultdict(set)
 for a,b in zip(word,word[1:]):assert a!=b;adj[a].add(b);adj[b].add(a)
 return adj
def arms(g):
 H={x for x in g if len(g[x])>=3};out=defaultdict(list)
 for x in sorted(H):
  for v in g[x]:
   a=x;l=1
   while v not in H:a,v=v,next(y for y in g[v] if y!=a);l+=1
   if x<v:out[x,v].append(l)
 return sorted(sorted(v) for v in out.values())
assert arms(graph((0,1,2,3,4,5,6,0,7,8,4)))==[[3,3,4]]
assert arms(graph((0,1,2,3,4,5,2,6,0,7,4)))==[[2],[2,2],[2,2]]
print('both P11 witness words reproduce exactly the stated support kernels')
