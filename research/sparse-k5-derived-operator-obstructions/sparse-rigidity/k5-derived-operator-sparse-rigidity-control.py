from itertools import combinations,product
from random import Random
P=2305843009213693951; rng=Random(912273)
pairs=list(combinations(range(5),2))
parts=[(A,D) for A in pairs for D in pairs if A<D and not set(A)&set(D)]
def det(M):
 M=[list(w) for w in M];ans=1
 for j in range(len(M)):
  k=next((k for k in range(j,len(M)) if M[k][j]%P),None)
  if k is None:return 0
  if k!=j:ans=-ans;M[k],M[j]=M[j],M[k]
  x=M[j][j]%P;ans=ans*x%P;inv=pow(x,-1,P)
  for i in range(j+1,len(M)):
   q=M[i][j]*inv%P
   for k in range(j+1,len(M)):M[i][k]=(M[i][k]-q*M[j][k])%P
 return ans
allMinor=0;blocks=0;literal=0
for p,k in [(3,2),(4,2),(4,3)]:
 n=2*p
 W={(i,j):[[[rng.randrange(1,10**9) for _ in range(p)] for _ in range(p)] for _ in range(2)] for i,j in pairs}
 def w(i,j,x,y):
  if i>j:return w(j,i,y,x)
  return W[i,j][(x//p)^(y//p)][x%p][y%p]
 for (a,b),(d,e) in parts:
  c=next(iter(set(range(5))-{a,b,d,e}))
  for x,y in product(range(p),repeat=2):
   M=[]
   for i in range(p):
    L=[]
    for j in range(p):
     s=sum((1 if z<p else -1)*w(a,c,x,z)*w(b,c,i,z)*w(c,d,z,y)*w(c,e,z,j) for z in range(n))
     L.append((s*w(a,d,x,y)*w(a,e,x,j)*w(b,d,i,y)*w(b,e,i,j))%P)
    M.append(L)
   for I,J in product(combinations(range(p),k),repeat=2):
    assert det([[M[i][j] for j in J] for i in I]),(p,k,(a,b),(d,e),x,y,I,J)
    allMinor+=1
   blocks+=1
 z=0;un=0
 for a in product(range(n),repeat=5):
   v=1 if sum(x>=p for x in a)%2==0 else -1
   for i,j in pairs:v*=w(i,j,a[i],a[j])
   z+=v;un+=abs(v);literal+=1
 assert z==0 and un>0
print(dict(fixtures=3,orientations=45,blocks=blocks,nonzeroMinors=allMinor,literalSignedTuples=literal))
