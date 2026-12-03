from pathlib import Path
from itertools import combinations
from math import gcd
from collections import Counter
import json

I=(0,1)+(0,)*14
arms=((0,1),(0,2,3,4,1),(0,5,6,7,8,1))
E={}
for j,U in enumerate(arms):
    for k,(a,b) in enumerate(zip(U,U[1:])):
        g=j if k==0 else 0
        E[a,b]=g;E[b,a]=-g

def step(x,g):
    if g==0:return x
    b=list(x)
    for j in range(2,len(x)):
        i=j
        sign=1
        while i>1 and (i&1)==abs(g)-1:
            i>>=1
            sign=1 if g>0 else -sign
            b[j]+=sign*x[i]
            if g>0:break
    return tuple(b)

def mul(a,b):return (a[0]+b[0],a[1]+b[1],a[2]+b[2]+a[0]*b[1])
def inv(a):return (-a[0],-a[1],-a[2]+a[0]*a[1])
def magnus_mul(x,y):
 n=len(x)
 return (0,)+tuple(sum(x[j>>i]*y[(1<<i)+(j&((1<<i)-1))]for i in range(j.bit_length()))for j in range(1,n))
def magnus_inv(x):
 b=[0,1]+[0]*(len(x)-2)
 for j in range(2,len(x)):
  b[j]=-sum(x[j>>i]*b[(1<<i)+(j&((1<<i)-1))]for i in range(j.bit_length()-1))
 return tuple(b)
def sets(W):
 g=I;V=[];D=set()
 for a,b in zip(W,W[1:]+W[:1]):
  for c,h in V:
   if c!=a:continue
   d=magnus_mul(g,magnus_inv(h))
   assert (d[2],d[3],d[5])!=(0,0,0)
   D.add(min(d,magnus_inv(d)))
  V.append((a,g));g=step(g,E[a,b])
 assert g==I
 return [(d[2],d[3],d[5])for d in D]
from fractions import Fraction
from itertools import product
W=json.loads(Path(__file__).with_name("chart.json").read_text())
assert len(W)==128
D=sets(W)
def val3(x):
 assert x!=0
 k=0
 while x%3==0:k+=1;x//=3
 return k
degree1=[(x,y)for x,y,z in D if x or y]
degree2=[z for x,y,z in D if not(x or y)]
assert len(degree1)==112 and len(degree2)==7 and sum(3**val3(z)for z in degree2)==9
directions=((1,0),(1,1),(1,2),(0,1))
L0=(None,*directions)
# Clock-period and quadratic bounds, grouped by the actual Frattini line.
n=3**7
worst=0
for A,B in directions:
 for L in L0:
  H=[(x,y)for x,y in degree1 if (x%3==y%3==0)or
      (L is not None and (x*L[1]-y*L[0])%3==0)]
  good=[]
  for u,v in product(range(-3,4),repeat=2):
   if (A*u+B*v)%3==0 or any(x*v==y*u for x,y in H):continue
   vals=[val3(x*v-y*u)for x,y in H]
   if any(k>=7 for k in vals):continue
   good.append(sum(2*3**((7+k)//2)for k in vals)+9)
  assert good and min(good)<n
  worst=max(worst,min(good))
assert worst==1629 and worst<n

# Exact short-theta localization: enumerate all T(1,4,5) cores of Petersen.
edges=sorted({tuple(sorted((i,(i+1)%5)))for i in range(5)}|
 {tuple(sorted((i+5,(i+2)%5+5)))for i in range(5)}|{(i,i+5)for i in range(5)})
tree={(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,9)}
chords=[e for e in edges if e not in tree]
vol={}
for i,(a,b) in enumerate(chords):
 vol[a,b]=tuple(int(k==i) for k in range(6))
 vol[b,a]=tuple(-x for x in vol[a,b])
zero=(0,)*6
theta=set()
for X in combinations(edges,10):
 V=[set()for _ in range(10)]
 for a,b in X:V[a].add(b);V[b].add(a)
 if sorted(map(len,V)) != [0,2,2,2,2,2,2,2,3,3]:continue
 a,b=[i for i,L in enumerate(V)if len(L)==3]
 P=[]
 for j in V[a]:
  u,v=a,j; C=zero;length=0
  while True:
   C=tuple(x+y for x,y in zip(C,vol.get((u,v),zero)));length+=1
   if v in (a,b):break
   u,v=v,next(iter(V[v]-{u}))
  P.append((length,v,C))
 if any(v!=b for ell,v,C in P) or sorted(ell for ell,v,C in P)!=[1,4,5]:continue
 P.sort()
 t,u,v=(z[2]for z in P)
 theta.add(tuple(tuple(x-y for x,y in zip(R,t))for R in (u,v)))
assert len(theta)==60
coords=list(product(range(6),repeat=3))
rows=[[(u[i]*v[j]-v[i]*u[j])*w[k]-w[i]*(u[j]*v[k]-v[j]*u[k])
       for i,j,k in coords]for u,v in sorted(theta)for w in (u,v)]
cols=[2,14,1,7,3,8,4,9,10,44,5,35,11,16,15,21,19,45,17,50,29,22,20,23,26,27,46,51,52,56,47,57,53,58,28,13,59,32,62,25,64,71,31,33,63,65,88,34,68,69,70,87,93,89,94,95,99,101,136,130,100,105,131,107,106,137,142,143,173,179]
minor=[[row[j]for j in cols]for row in rows[:70]]
def determinant(A):
 A=[a[:]for a in A];n=len(A);q=1;sg=1
 for k in range(n-1):
  h=next(i for i in range(k,n)if A[i][k])
  if h!=k:A[k],A[h]=A[h],A[k];sg=-sg
  pivot=A[k][k]
  for i in range(k+1,n):
   for j in range(k+1,n):
    a=A[i][j]*pivot-A[i][k]*A[k][j]
    assert a%q==0
    A[i][j]=a//q
   A[i][k]=0
  q=pivot
 return sg*A[-1][-1]
def rank3(A):
 R={};n=len(A[0])
 for row in A:
  a=[x%3 for x in row]
  for i,b in R.items():
   k=a[i]
   if k:a=[(x-k*y)%3 for x,y in zip(a,b)]
  i=next((i for i in range(n)if a[i]),None)
  if i is not None:R[i]=[x*pow(a[i],-1,3)%3 for x in a]
 return len(R)
d=determinant(minor);rr=rank3(minor)
assert d==-2301277704660 and rr==50 and val3(d)==21
print('Universal chart: 128 steps, 112 degree-one and 7 degree-two differences;','maximum forbidden probes',worst,'of',n)
print('Cubic localization: 60 thetas, determinant',d,'rank modulo 3',rr,
      '(largest possible 3-adic Smith exponent 2).')
