from collections import Counter
from itertools import permutations
from pathlib import Path
from hashlib import sha256
import sys
from functools import cache

def bits(x):
 while x:
  u=x&-x;x^=u;yield u.bit_length()-1
def ren(x,p):
 return sum(((x>>i)&1)<<p[i]for i in range(4))
def pal(x,p):
 return sum(((x>>(2*i))&3)<<(2*p[i])for i in range(4))
def whole(x):
 return x|((1^(x&3)^((x>>2)&3)^((x>>4)&3))<<6)
def pure(F,S):
 for i in range(4):
  for j in range(i+1,4):
   if not (1<<i)&S or not (1<<j)&S:continue
   a=(1<<(2*i))|(1<<(2*j));b=a<<1
   if all(x^a in F and x^b in F for x in F):return True
 return False
P=list(permutations(range(4)))
mid=set();cap=set()
data=Path(sys.argv[1]).read_bytes()
assert sha256(data).hexdigest()=='92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7'
for row in data.decode().splitlines():
 a,c=row.split();C=tuple(int(x)for x in c);S=sum(1<<j for j in range(4)if C[1<<j]);xs=list(map(whole,bits(int(a,16))))
 if S.bit_count()>3:continue
 for p in P:
  X=ren(S,p)
  if not (X==7 or (X and not X&~6)):continue
  F=frozenset(pal(x,p)for x in xs)
  D=[0]*16
  for i,n in enumerate(C):D[ren(i,p)]=n
  if X==7:mid.add((F,tuple(D)))
  else:cap.add((F,tuple(D)))

def act(w,c):return (0,1,2,3)[w] if c==1 else (0,2,1,3)[w] if c==2 else (0,3,2,1)[w]
def palette(w,c):
 return sum(act((w>>(2*i))&3,c)<<(2*i) for i in range(3))
def getcut(C,mask,p): return C[mask] if not p else C[15^mask]
def getmat(C):
 D=[]
 for mask in (0,2,4,6):
  for L,R in product(range(2),repeat=2):
   D.append(min((L!=i)+(i!=j)+(j!=k)+(k!=R)+(x!=i)+(x!=k)+getcut(C,mask|x,j)
                        for i,j,k,x in product(range(2),repeat=4)))
 return tuple(min(2,d) for d in D)
def getrel(F):
 T=set();p=1
 for a,b in product((1,2,3),repeat=2):
  if a==b or p==a:continue
  r=a^b
  for q in (1,2,3):
   if q==b:continue
   for f in F:
    v=palette(f,r)
    if v&3==r^p^q:T.add(((v>>2),q))
 return frozenset(T)
from itertools import product
def norm(a,b):return min(4,a,b+1)
def pair(C,m):return getcut(C,m,0),getcut(C,m,1)
def rooted_fork(S,T):
 F,C=S;G,D=T
 B=set()
 for f,g in product(F,G):
  for a,b in ((2,3),(3,2)):B.add(palette(f,a)^palette(g,b))
 H=[0]*16
 for m in range(16):
  f,g=pair(C,m);i,j=pair(D,m)
  H[m]=norm(f+i,g+j)
 return frozenset(B),tuple(H)
def raw(a):
 return frozenset({1<<(2*a)}),tuple((m>>a)&1 for m in range(16))
V={raw(1):1,raw(2):2}
while not cap<=V.keys():
 W=V.copy()
 for (S,s),(T,t) in product(V.items(),repeat=2):W.setdefault(rooted_fork(S,T),(s,t))
 assert len(W)>len(V)
 V=W
C=sorted(cap,key=lambda x:(sorted(x[0]),x[1]))
print('physical 2-mark twigs representatives')
for i,c in enumerate(C):print(i,V[c])
M={}; N=0
for F,C0 in mid:
 if not pure(F,7) and C0[1]>=2: 
  M.setdefault((getrel(F),getmat(C0)),[]).append((F,C0));N+=1
print('eligible raw states',N,'matrix types',len(M))
D=tuple(int(L!=R) for mask in (0,2,4,6) for L,R in product(range(2),repeat=2))
def add(R,D,G,E):
 V=frozenset((v^(palette(f,c^d)>>2),d) for v,c in R for d in (1,2,3) if c!=d for f in G)
 W=tuple(min(2,min(D[i+2*L+p]+(p!=R)+getcut(E,mask,p) for p in range(2)))
       for k,mask in enumerate((0,2,4,6)) for i in (4*k,) for L,R in product(range(2),repeat=2))
 return V,W
seen={(frozenset({(0,1)}),D):()}
curr=list(seen);found={}
depth=0
while curr:
 print('level',depth,'states',len(curr))
 nxt=[]
 for R,W in curr:
  for F,E in M:
   if (F,E) not in found and R<=F and all(u>=v for u,v in zip(W,E)):
    found[F,E]=seen[R,W]
  for i,(F,E) in enumerate(C):
   N=add(R,W,F,E)
   if N not in seen:
    seen[N]=seen[R,W]+(i,)
    nxt.append(N)
 curr=nxt
 depth+=1
assert len(M)==16 and len(found)==12 and len(seen)==32
assert sum(map(len,M.values()))==75
print('covered raw',sum(len(M[k])for k in found))
def key(u):
 F,E=u
 return sorted(F),E
for u in sorted(M,key=key):
 F,E=u
 print(''.join(hex(a)[2:]+str(b) for a,b in sorted(F)),''.join(map(str,E)),','.join(map(str,found[u])) if u in found else '-')
def conflicts(a,b):return bool(a&b and (a&b)!=a and (a&b)!=b)
def templates(R,W,F,E):
 if not R<=F:return set()
 bad={i for i,(w,e) in enumerate(zip(W,E)) if w<e}
 if any(W[i]!=1 or E[i]!=2 for i in bad):return set()
 ans=set()
 for mask in range(1,31):
  # Visible word indexing agrees: y,z become bits 0,1 of the five-mark set.
  for L,R in product(range(2),repeat=2):
   i=(mask&3)*4+L*2+R
   if i in bad:ans.add((mask if not L else 31^mask,mask if not R else 31^mask))
 return ans
def solve_lamilar(T):
 @cache
 def f(L,R):
  options=None
  for Z in T:
   if any(a in L and b in R for a,b in Z):continue
   S=[(a,b)for a,b in Z if not any(conflicts(a,x) for x in L) and not any(conflicts(b,x) for x in R)]
   if not S:return None
   if options is None or len(S)<len(options):options=S
  if options is None:return L,R
  for a,b in sorted(options):
   z=f(L|{a},R|{b})
   if z:return z
  return None
 return f(frozenset(),frozenset())
for F,E in sorted(set(M)-set(found),key=key):
 T={frozenset(A) for V,W in seen if (A:=templates(V,W,F,E))}
 # Only retain inclusion-minimal failure clauses.
 T=sorted([x for x in T if not any(y<x for y in T)],key=lambda x:(len(x),sorted(x)))
 print('LAM',sorted(F),len(T),[len(x)for x in T],solve_lamilar(T))
 for Q in T:print('  templates',sorted(Q))
print('Candidate concrete library')
for F,E in sorted(set(M)-set(found),key=key):
 ks={(3,12),(6,9),(7,8),(4,11)}
 for (R,W),p in seen.items():
  if R<=F and (bad:=tuple(i for i,(w,e) in enumerate(zip(W,E)) if w<e)) in ks and all(W[i]==1 and E[i]==2 for i in bad):
   print('GATE', ''.join(hex(a)[2:]+str(b) for a,b in sorted(F)), ''.join(map(str,E)), ','.join(map(str,p)), ','.join(map(str,bad)))
