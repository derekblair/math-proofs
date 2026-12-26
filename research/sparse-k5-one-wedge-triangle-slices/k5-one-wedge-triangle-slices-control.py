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
from collections import Counter
stat=Counter()
def K4vec(n,F,threshold):
 Roles=(0,1,3,4)
 live={(i,z) for i in Roles for z in range(n[i])}
 def w(a,b):
  if a[0]>b[0]:return w(b,a)
  if a[0]==b[0]:return 0
  return F[a[0],b[0]][a[1]][b[1]]
 out={}
 def add(x,t):
  key=x[3][1],x[4][1]
  out[key]=out.get(key,0)+t
 while live:
  v=min(live,key=lambda a:(sum(bool(w(a,b)) for b in live),a))
  nei=[q for q in live if w(v,q)]
  if len(nei)>threshold:break
  stat['pins'+str(v[0])]+=1
  R=[i for i in Roles if i!=v[0]]
  for xs in product(*[[b for b in nei if b[0]==r] for r in R]):
   D={u[0]:u for u in (v,*xs)};z=1
   for i,j in G:
    if i in Roles and j in Roles:z*=w(D[i],D[j])
   if z:add(D,z);stat['peeledHits']+=1
  live.remove(v)
 for d,e in product(*[[a for a in live if a[0]==i] for i in (3,4)]):
  if not w(d,e):continue
  out[d[1],e[1]]=out.get((d[1],e[1]),0)+sum(
    w(a,b)*w(a,d)*w(b,d)*w(a,e)*w(b,e)
    for a,b in product(*[[q for q in live if q[0]==i] for i in (0,1)]))
  stat['denseEntries']+=1
 return out
def run(n,F,W,threshold):
 R={(a,b):F[0,1][a][b] for a,b in product(range(n[0]),range(n[1])) if F[0,1][a][b]}
 fac=rankf(R,F[0,2],F[1,2],n[2],min(n[2],len(R)))
 assert fac is not None
 U,V=fac;z=0
 for i,row in enumerate(V):
  A=[[0]*n[1] for _ in range(n[0])]
  for j,((a,b),ab) in enumerate(R.items()):
   A[a][b]=ab*W[0][a]*W[1][b]*U[j][i]
  DD=dict(F)
  DD[0,1]=A
  DD[3,4]=[[int(x!=0) for x in rr] for rr in F[3,4]]
  K=K4vec(n,DD,threshold)
  for d,e in product(range(n[3]),range(n[4])):
   B=sum(W[2][c]*row[c]*F[2,3][c][d]*F[2,4][c][e] for c in range(n[2]))
   z+=K.get((d,e),0)*B*F[3,4][d][e]*W[3][d]*W[4][e]
 return z
def brute(n,F,W):
 ans=0
 for x in product(*(range(t) for t in n)):
  z=1
  for i,j in G:z*=F[i,j][x[i]][x[j]]
  for i in range(5):z*=W[i][x[i]]
  ans+=z
 return ans
for i in range(150):
 n=[rng.randrange(2,5) for _ in range(5)]
 F={(i,j):[[rng.randrange(-2,3) for _ in range(n[j])] for _ in range(n[i])] for i,j in G}
 W=[[rng.randrange(-2,3) for _ in range(d)] for d in n]
 if i%4==0:
  row=[rng.choice((-2,-1,1,2)) for _ in range(n[2])]
  F[0,2]=[row[:] for _ in range(n[0])]
  F[1,2]=[[1/Q(v) for v in row] for _ in range(n[1])]
 expect=brute(n,F,W)
 for t in [0,3,100]:assert run(n,F,W,t)==expect
stat['fixtures']=150;stat['signedSplits']=450;stat['restrictedNorms']=counts[0]
assert all(stat['pins'+str(v)] for v in (0,1,3,4)) and stat['denseEntries'] and stat['peeledHits']

def skelet(M):
 I=[];J=[];U=[[] for _ in M];V=[]
 while True:
   hit=next(((i,j) for i in range(len(M)) for j in range(len(M[0]))
       if M[i][j]!=sum(U[i][k]*V[k][j] for k in range(len(I)))),None)
   if hit is None:return U,V
   i,j=hit;I.append(i);J.append(j)
   P=solve([[M[i][j] for j in J] for i in I])
   U=[[sum(M[i][J[k]]*P[k][l] for k in range(len(I))) for l in range(len(I))] for i in range(len(M))]
   V=[[M[i][j] for j in range(len(M[0]))] for i in I]
def runT(n,F,W):
 keys=[(a,b) for a,b in product(range(n[0]),range(n[1])) if F[0,1][a][b]]
 if not keys:return 0,[]
 U,V=skelet([[F[0,2][a][c]*F[1,2][b][c] for c in range(n[2])] for a,b in keys])
 z=0;rs=[]
 for i,row in enumerate(V):
  T=[[W[3][d]*W[4][e]*F[3,4][d][e]*sum(W[2][c]*row[c]*F[2,3][c][d]*F[2,4][c][e] for c in range(n[2])) for e in range(n[4])] for d in range(n[3])]
  X,Y=skelet(T);rs.append(len(Y))
  for j,yr in enumerate(Y):
   for k,(a,b) in enumerate(keys):
    p=sum(X[d][j]*F[0,3][a][d]*F[1,3][b][d] for d in range(n[3]))
    q=sum(yr[e]*F[0,4][a][e]*F[1,4][b][e] for e in range(n[4]))
    z+=W[0][a]*W[1][b]*F[0,1][a][b]*U[k][i]*p*q
 return z,rs
nn=0;zeros=0
for t in range(175):
 n=[rng.randrange(1,5) for _ in range(5)]
 F={(i,j):[[rng.randrange(-2,3) for _ in range(n[j])] for _ in range(n[i])] for i,j in G}
 W=[[rng.randrange(-2,3) for _ in range(d)] for d in n]
 q,r=runT(n,F,W);assert q==brute(n,F,W);nn+=bool(q);zeros+=sum(x==0 for x in r)
def rmod(a,P):
 M=[[Q(v).numerator*pow(Q(v).denominator,-1,P)%P for v in row] for row in a]
 i=0
 for j in range(len(M[0])):
  k=next((k for k in range(i,len(M)) if M[k][j]),None)
  if k is None:continue
  M[i],M[k]=M[k],M[i];inv=pow(M[i][j],-1,P)
  for k in range(i+1,len(M)):
   scale=M[k][j]*inv%P
   M[k]=[(a-scale*b)%P for a,b in zip(M[k],M[i])]
  i+=1
  if i==len(M):break
 return i
for n in range(2,8):
 S=[[1+int(a==b) for b in range(n)] for a in range(n)]
 F={(i,j):S for i,j in G}
 F[0,1]=[[int(a==b) for b in range(n)] for a in range(n)]
 F[1,2]=[[1/Q(v) for v in row] for row in S]
 F[3,4]=[[Q(1,n+2+int(d==e)) for e in range(n)] for d in range(n)]
 W=[[1]*n for _ in range(5)]
 ans,r=runT([n]*5,F,W);assert ans==brute([n]*5,F,W) and r==[1]
 def g(i,j,a,b):return F[i,j][a][b] if i<j else F[j,i][b][a]
 R={(i,j):[(a,b) for a,b in product(range(n),repeat=2) if F[i,j][a][b]] for i,j in G}
 # All prior global role choices fail, not just the designated pair.
 for i,j in G:
  ranks=[rmod([[g(i,k,a,z)*g(j,k,b,z) for z in range(n)] for a,b in R[i,j]],101) for k in range(5) if k not in (i,j)]
  assert sorted(ranks)[1]>=n
 for ij in G:
  for kl in G:
   if ij>=kl or set(ij)&set(kl):continue
   i,j=ij;k,l=kl
   assert rmod([[g(i,k,a,c)*g(i,l,a,d)*g(j,k,b,c)*g(j,l,b,d) for c,d in R[kl]] for a,b in R[ij]],101)>=n
stat.update(cancellationFixtures=175,cancellationNonzero=nn,zeroSliceRanks=zeros,strictFamilies=6,globalWedgeRankTests=180,globalCompositeRankTests=90)
print(dict(stat))

