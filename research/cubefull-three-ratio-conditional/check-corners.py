from math import gcd,prod
from random import Random
rng=Random(41109)
PQS=(3,4,5); primes=[2,3,5,7,11,13,17,19,23,29,31]
def valuation(K,pr): 
 z=0
 while K%pr==0:z+=1;K//=pr
 return z
def layers(xs):
 L=[xs]
 while len(L[-1])>1:
  a=L[-1];L.append([a[i]*a[i+1] if i+1<len(a) else a[i] for i in range(0,len(a),2)])
 return L
def residues(x,L):
 r=[x%L[-1][0]]
 for level in reversed(L[:-1]):r=[r[i//2]%k for i,k in enumerate(level)]
 return r
def root(x,p):
 assert x>0
 a,b=0,1
 while b**p<x:b*=2
 while b-a>1:
  m=(a+b)//2
  if m**p<x:a=m
  else:b=m
 assert b**p==x
 return b
def extraction(Ks):
 T=layers(Ks);P=prod(primes);Emax=max(Ks).bit_length()+1
 prev=[1]*len(Ks);above=[1]*len(Ks);E=[{} for _ in Ks]
 for j in range(1,Emax+1):
  g=[gcd(K,r) for K,r in zip(Ks,residues(P**j,T))]
  cur=[x//y for x,y in zip(g,prev)]
  if j>1:
   for i,(a,b) in enumerate(zip(above,cur)):
    assert a%b==0
    if a!=b:E[i][j-1]=a//b
  prev,above=g,cur
 return E
def Ppow(E,i):return E.get(i,1)
def Pmod(E,i):return prod(v for e,v in E.items() if e%3==i)
def pair(K,p,q,E):
 ps={p,q}
 if ps=={4,5}:
  a,b=Ppow(E,4),Ppow(E,5);assert a**4*b**5==K
  return {4:a,5:b}
 d=max(ps);b=Pmod(E,d%3);a=root(K//b**d,3)
 assert a**3*b**d==K
 return {3:a,d:b}
def endpoint(K,E):
 b,c=Pmod(E,1),Pmod(E,2)
 a=root(K//(b**4*c**5),3)
 assert a**3*b**4*c**5==K
 return {3:a,4:b,5:c}
def split(K,p,E):
 q,r=[j for j in PQS if j!=p]
 if p==3:
  A={4:Ppow(E,4),5:Ppow(E,5)}
  a=root(K//(A[4]**4*A[5]**5),3)
 else:
  a=Ppow(E,p);M=K//a**p; B={}
  for j,v in E.items():
   w=v//a if j==p else v
   if w>1:B[j]=w
  A=pair(M,q,r,B)
 return a,A
def plant():
 a=[{3:1,4:1,5:1},{3:1,4:1,5:1}]
 for p in primes:
  j=rng.randrange(3)
  if j==2:continue
  e=rng.choice((0,3,4,5,6,7,8,9,10,11,14,16,20))
  if e%3:a[j][e%3+3]*=p;e-=e%3+3
  if e:a[j][3]*=p**(e//3)
 return a
K=[];receipts=[];P=[]
for _ in range(60):
 for p in PQS:
  A=plant()
  for s in (0,1):
   U,V=A[s],A[1-s]
   L=U[p]**p;R=prod(V[q]**q for q in PQS if p!=q)
   K.append(L*R);receipts.append((p,U,V))
   P.append(prod(U[q]**q for q in PQS if q!=p))
End=[prod(a[q]**q for q in PQS) for _ in range(100) for a in plant()]
E=extraction(K+P+End)
for i,(p,U,V) in enumerate(receipts):
 a,B=split(K[i],p,E[i]);assert a==U[p] and B=={q:V[q] for q in PQS if p!=q}
 q,r=[j for j in PQS if j!=p]
 assert pair(P[i],q,r,E[i+len(K)])=={j:U[j] for j in (q,r)}
for K0,E0 in zip(End,E[len(K)+len(P):]):endpoint(K0,E0)
for K0,E0 in zip(K+P+End,E):
 assert E0=={e:prod(p for p in primes if valuation(K0,p)==e) for e in set(valuation(K0,p) for p in primes) if e}
print(dict(splitCorners=len(K),secondPairs=len(P),endpointCorners=len(End),distinctValuationLayerChecks=len(E)))
