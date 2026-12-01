from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from math import factorial,prod
import random
R=random.Random(788236017)
δ,β=F('.0093'),F('1.440184')
L=1+2*δ;M=1+6*δ
T={
 'colored cycles':F('1.8'),
 'inherited four-hub':F('1.961'),
 'theta high':2-δ,'theta no-direct masked':(1+4*δ)*F(5,3),
 'theta one residual light':M+F('.5'),'theta one residual heavy':M-F('.5')+1,
 'theta two residual light':M+F('.85'),'theta two residual heavy':M-F('.85')+M*F(5,3),
 'boat low':1+2*F('.495'),'boat anchor':L-F('.495')+L*β,
 'K5-e':F(23,13)
}
assert max(T.values())==F('1.9907')<F('1.991')
assert F(5,13)*(1+F(10,13))<F(10,13)
for k,v in sorted(T.items()):print(k,v,f'{float(v):.12f}')

def mm(A,B):
 return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def trans(A):return [list(a) for a in zip(*A)]
def edge(n):return [[R.choice((-2,-1,0,0,1,2)) for _ in range(n)] for __ in range(n)]
def full(n,E,roles):
 return sum(prod(f[z[i]][z[j]] for i,j,f in E) for z in product(range(n),repeat=roles))

def boat(n,cut,hub):
 # interior roles (1,2),(3,4),(5,6), hubs 0 and 7.
 A,B,C=[list(edge(n) for i in range(3)) for j in range(3)]
 V=range(n)
 E=[(0,1,A[0]),(1,2,A[1]),(2,7,A[2]),(0,3,B[0]),(3,4,B[1]),(4,7,B[2]),(0,5,C[0]),(5,6,C[1]),(6,7,C[2])]
 ref=full(n,E,8)
 if hub:
  mats=[mm(mm(*x[:2]),x[2]) for x in (A,B,C)]
  ans=sum(prod(Q[a][b] for Q in mats) for a,b in product(V,repeat=2))
  return ans==ref
 P,Q=defaultdict(lambda:defaultdict(int)),defaultdict(lambda:defaultdict(int))
 for h,a,b,c in product(V,repeat=4):
  z=[A[0][h][a],B[0][h][b],C[0][h][c]]
  if all(z):P[a][b,c]+=prod(z)
  z=[A[2][a][h],B[2][b][h],C[2][c][h]]
  if all(z):Q[a][b,c]+=prod(z)
 PH={a for a in P if len(P[a])>=cut};QH={a for a in Q if len(Q[a])>=cut}
 PL=set(P)-PH;QL=set(Q)-QH
 v=0
 for a,d in product(PL,QL):
  v+=sum(w*z*A[1][a][d]*B[1][b][e]*C[1][c][f]
           for (b,c),w in P[a].items() for (e,f),z in Q[d].items())
 def route(P,Q,H,S,M,B,C):
  v=0
  for a in H:
   ZZ=defaultdict(int)
   for d in S:
    for e,w in Q[d].items():ZZ[e]+=M[a][d]*w
   X=[[P[a][b,c] for c in V] for b in V]
   Y=[[ZZ[e,f] for f in V] for e in V]
   # Explicit cycle sum is independent of the row join on the low route.
   v+=full(n,[(0,1,X),(0,2,B),(1,3,C),(2,3,Y)],4)
  return v
 v+=route(P,Q,PH,set(Q),A[1],B[1],C[1])
 v+=route(Q,P,QH,PL,trans(A[1]),trans(B[1]),trans(C[1]))
 return v==ref

def diamond5(n,pattern):
 V=range(n)
 E={(i,j):edge(n) for i in range(5) for j in range(i+1,5) if (i,j)!=(3,4)}
 ref=full(n,[(i,j,X) for (i,j),X in E.items()],5)
 if pattern==0:
  # Literal triple-axis matrices checked against 5-role enumeration.
  def planes(s):
   return mm([[E[0,s][a][t]*E[1,s][b][t] for t in V] for a,b in product(V,repeat=2)],trans(E[2,s]))
  P,Q=planes(3),planes(4)
  val=sum(E[0,1][a][b]*E[0,2][a][c]*E[1,2][b][c]*P[a*n+b][c]*Q[a*n+b][c] for a,b,c in product(V,repeat=3))
 else:
  # Every possible low universal anchor, its edge factors used as unaries.
  v=pattern-1; aa,bb=[i for i in range(3) if i!=v]
  def w(i,j,a,b):return E[i,j][a][b] if i<j else E[j,i][b][a]
  val=0
  for h in V:
   H=[]
   for s in (3,4):
    H.append(mm([[w(aa,s,a,t)*w(v,s,h,t) for t in V] for a in V],
               [[w(bb,s,b,t) for b in V] for t in V]))
   val+=sum(w(v,aa,h,a)*w(v,bb,h,b)*w(aa,bb,a,b)*H[0][a][b]*H[1][a][b] for a,b in product(V,repeat=2))
 return val==ref

for i in range(110):assert boat(2+i%2,1+i%10,i%5==0)
for i in range(90):assert diamond5(2+i%3,i%4)
print('110 signed boat controls with variable thresholds and 90 signed near-clique controls')

def partitions(a,n):
 if len(a)==n:yield a;return
 for j in range(max(a)+2):yield from partitions(a+(j,),n)

def path_generic(W,k,inject):
 ans=0
 def walk(p,w):
  nonlocal ans
  if len(p)==k:ans+=w;return
  for u,t in W[p[-1]].items():
   if not inject or u not in p:walk(p+(u,),w*t)
 for v in W:walk((v,),1)
 return ans
for k in range(2,11):
 # 11+ vertices but low degree, allowing direct signed length-(k-1) search
 # and a separately implemented signed quotient-expression replay.
 n=12;W={v:{} for v in range(n)}
 for i in range(n):
  if R.random()<.18:continue
  t=R.choice((-2,-1,1,2));j=(i+1)%n
  W[i][j]=W[j][i]=t
 mu={}
 for P in partitions((0,),k):
  if any(x==y for x,y in zip(P,P[1:])):continue
  cc=Counter(P);mu[P]=prod((-1)**(v-1)*factorial(v-1) for v in cc.values())
 ans=0
 def walk2(xs,w):
  global ans
  if len(xs)==k:
   by=defaultdict(list)
   for i,v in enumerate(xs):by[v].append(i)
   def perm_parts(ii):
    d=by[ii]; lists=[]
    for local in partitions((0,),len(d)):lists.append([tuple(d[j] for j,w in enumerate(local) if w==p) for p in range(max(local)+1)])
    return lists
   coef=0
   for p in product(*(perm_parts(j) for j in by)):
    pp={u:min(g) for s in p for g in s for u in g}
    rank={p:i for i,p in enumerate(sorted(set(pp.values())))}
    coef+=mu[tuple(rank[pp[u]] for u in range(k))]
   ans+=coef*w
   return
  for u,t in W[xs[-1]].items():walk2(xs+(u,),w*t)
 for v in W:walk2((v,),1)
 assert ans==path_generic(W,k,True)
print('partition-weighted walk inversion versus literal injective paths k=2 through 10')
