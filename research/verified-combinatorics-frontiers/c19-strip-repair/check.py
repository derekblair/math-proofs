from itertools import product
from collections import Counter
P=list(product(range(21),range(19)))
I=[tuple(map(int,l.split()))for l in open('strip47.txt')]
def d(x,y,n):return min((x-y)%n,(y-x)%n)
def conf(p,q):return d(p[0],q[0],21)<4 and d(p[1],q[1],19)<2
assert len(I)==len(set(I))==47 and all(not conf(v,w)for k,v in enumerate(I)for w in I[:k])
R={v for v in I if (v[0]-11)%21<18}
K=[p for p in P if all(not conf(p,q)for q in I if q not in R)]
assert len(R)==40 and len(K)==277
W=(1<<len(K))-1
def mask(it):return sum(1<<j for j in it)
def ix(z):
 while z:
  p=z&-z;z^=p;yield p.bit_length()-1
J={(x,t):mask(i for i,(a,b) in enumerate(K)if (a-x)%21<4 and (b-t)%19<2)for x,t in P}
allB=sorted(set(J.values()))
fixed=set();forbidden=0;nc=0
for l in open('FACE-COVERS.in'):
 D,n,*C=map(int,l.split())
 assert D>0 and n>0 and len(C)==3*n
 L=[tuple(C[i:i+3])for i in range(0,len(C),3)]
 assert all((x,t) in J and w>0 for x,t,w in L)
 s=sum(w for x,t,w in L)
 c=[sum(w for x,t,w in L if J[x,t]>>i&1)for i in range(len(K))]
 assert min(c)>=D and 4*s==161*D
 b=5*s-201*D; assert b>=0
 fixed|={J[x,t]for x,t,w in L if w>b}
 forbidden|=mask(i for i,w in enumerate(c)if w-D>b)
 nc+=1
assert nc==72 and len(fixed)==176 and forbidden.bit_count()==111
print('verified 72 covers; 176 saturated masks; 111 forbidden fibers')
# Saturation of A and clique upper for B force B\A unused if A⊆B.
while True:
 old=forbidden
 for A in fixed:
  for B in allB:
   if (A&~forbidden)&~B==0:forbidden|=B&~A
 if old==forbidden:break
F=sorted(set(A&~forbidden for A in fixed))
B=sorted(set(A&~forbidden for A in allB if A&~forbidden))
assert all(F)
raw=open('PROJECTION-CONSTRAINTS.in').read().splitlines()
assert list(map(int,raw[0].split()))==[len(K),len(F),len(B),forbidden]
assert list(map(int,raw[1:]))==F+B
coords=list(ix(W&~forbidden))
n=len(coords);assert n==166
A=[tuple(int(Q>>i&1)for i in coords)for Q in B]
b=[5]*len(A)
E=[tuple(int(Q>>i&1)for i in coords)for Q in F]+[(1,)*n]
d0=[5]*len(F)+[201]
nr=0;contradiction=False
for l in open('OBBT-CERTS.in'):
 assert not contradiction
 i,sign,D,nL,nM,*Z=map(int,l.split())
 assert 0<=i<n and sign in (-1,0,1) and D>0 and len(Z)==2*(nL+nM)
 L=list(zip(Z[:2*nL:2],Z[1:2*nL:2]))
 M=list(zip(Z[2*nL::2],Z[2*nL+1::2]))
 assert all(0<=j<len(A) and w<0 for j,w in L)
 assert all(0<=j<len(E) and w!=0 for j,w in M)
 V=[sum(w*A[j][u]for j,w in L)+sum(w*E[j][u]for j,w in M)for u in range(n)]
 target=[sign*int(u==i)for u in range(n)]
 assert all(x<=D*y for x,y in zip(V,target))
 score=sum(w*b[j]for j,w in L)+sum(w*d0[j]for j,w in M)
 if sign==0:
  assert score>0
  contradiction=True
  print('exact final contradiction: 0 >=',score,'/',D)
 else:
  c=-((-score)//D)
  A.append(tuple(-v for v in target));b.append(-c)
  nr+=1
  print('integer bound at coordinate',K[coords[i]],'sign',sign,'rational',score,'/',D,'rounded',c)
assert nr==11 and contradiction
print('projected target 201 impossible; exact wide repair optimum 200')
