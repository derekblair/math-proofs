from itertools import permutations,product
import random
def graph(p):
 n=len(p)
 return {(i,i+1)for i in range(n-1)}|{(n+i,n+i+1)for i in range(n-1)}|{(i,n+p[i])for i in range(n)}
def validate(p,D):
 n=len(p)
 assert D<=graph(p)
 G=[[]for _ in range(2*n)]
 for a,b in D:G[a].append(b);G[b].append(a)
 assert all(len(L)==(1 if i in (0,n) else 2)for i,L in enumerate(G))
 seen={0};i=0
 while i!=n:
  [j]=[j for j in G[i]if j not in seen]
  seen.add(j);i=j
 assert len(seen)==2*n
def construct(p,W):
 n=len(p);W=sorted(W);D=set(W[:-1]);S=D|{x+1 for x in D}|{W[-1]}
 return graph(p)-({(x,x+1) for x in D}|{(x+n,x+n+1)for x in D}|{(i,n+p[i])for i in range(n)if i not in S})
def one(p):
 h=len(p)-1;W={h};i=p[h]
 while i not in W:W.add(i);i=p[i]
 return construct(p,W)
C=0
for n in range(1,15):
 for e in (0,1):
  I=list(range(e,n,2))
  for J in permutations(I):
   p=list(range(n))
   for i,j in zip(I,J):p[i]=j
   validate(p,one(p));C+=1
print('literal all one-parity masks through width 14:',C,flush=True)
r=random.Random(11693);hits=0
for _ in range(3000):
 n=r.randrange(5,80);h=n-1
 W=sorted({h}|{i for i in range(h%2,h,2)if r.random()<.4})
 E=[i+1 for i in W[:-1]]
 m=len(W);bp=r.sample(range(1,m),m-1);bp=[0]+bp
 cyc=r.sample(range(m),m);a=[0]*m
 for i,j in zip(cyc,cyc[1:]+cyc[:1]):a[i]=bp[j]
 p=list(range(n))
 for i,j in zip(W,a):p[i]=W[j]
 for i,j in zip(E,bp[1:]):p[i]=E[j-1]
 for e in (0,1):
  U=[i for i in range(e,n,2)if i not in W and i not in E]
  for i,j in zip(U,r.sample(U,len(U))):p[i]=j
 validate(p,construct(p,W));hits+=1
print('literal general successor-cycle masks:',hits,flush=True)

def fixture(q):
 k=len(q)+5;p=[0]+[x+1 for x in q]+[k-2,k-1,k-4,k-3]
 a,b=1,k-1
 A=lambda i:i+2*(i>=a)
 B=lambda i:i+2*(i>=b)
 P=[-1]*(k+2)
 for i,j in enumerate(p):P[A(i)]=B(j)
 for e in (0,1):P[a+e]=b+(e^((a^b)&1))
 assert P[0]==0 and all((i^j)&1==0 for i,j in enumerate(P))
 assert all(max(P[:i])>=i for i in range(2,k+2))
 # Literal old synchronized factor path A0-A1-A2-B0-B1-A3? Obtain
 # the exact three-rung path by tiny DFS, then attach rail prefixes.
 local=[2,3,0,1];J=graph(local)
 def path(u,seen):
  if u==4:return [] if len(seen)==8 else None
  for x,y in J:
   v=y if x==u else x if y==u else -1
   if v<0 or v in seen:continue
   S=path(v,seen|{v})
   if S is not None:return [(min(u,v),max(u,v))]+S
 D={(i,i+1) for i in range(k-4)}|{(k+i,k+i+1)for i in range(k-4)}
 L=lambda i:i+k-4 if i<4 else i+2*k-8
 D|={(L(x),L(y))for x,y in path(0,{0})}
 validate(p,D)
 ka=k+2
 lift=lambda i:A(i) if i<k else ka+B(i-k)
 D1={(lift(x),lift(y))for x,y in D if (x,y) not in [(a-1,a),(k+b-1,k+b)]}
 hasB=(k+b-1,k+b)in D
 assert (a-1,a)in D
 D1|={(a-1,a),(a+1,a+2)}
 if hasB:
  D1|={(a,a+1),(ka+b-1,ka+b),(ka+b,ka+b+1),(ka+b+1,ka+b+2)}
 else:
  D1|={(a,ka+P[a]),(a+1,ka+P[a+1]),(ka+b,ka+b+1)}
 validate(P,D1)
 # Literally strip fixed first column and the two links.
 ren=lambda i:i-1 if i<ka else i-2
 D2={(ren(i),ren(j))for i,j in D1 if i not in (0,ka) and j not in (0,ka)}
 validate([x-1 for x in P[1:]],D2)
for _ in range(1500):
 n=r.randrange(0,65);q=list(range(n))
 for e in (0,1):
  I=list(range(e,n,2));J=r.sample(I,len(I))
  for i,j in zip(I,J):q[i]=j
 fixture(q)
print('literal irreducible insertion/trim fixtures: 1500',flush=True)
