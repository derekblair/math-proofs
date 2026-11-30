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
assert all(c in V for c in C)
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
# Two terminal colors normalized to entry=A; output color and packed two-marker load.
def pp(c,w):
 return act(w&3,c)|(act(w>>2,c)<<2)
def plus(R,G):
 # first relay then a single rooted offpath twig; G supplies normalized stem A loads.
 return frozenset((n^(palette(f,c^d)>>2),d) for n,c in R for d in (1,2,3) if d!=c for f in G)
def addcut(D,C,k):
 return tuple(min(k,min(D[i+2*L+p]+int(p!=R)+getcut(C,m,p)for p in range(2)))
       for j,m in enumerate((0,2,4,6)) for i in (4*j,) for L,R in product(range(2),repeat=2))
def outer(cap_clip):
 st={(frozenset({(0,1)}),D,0,0):()}
 cur=list(st)
 dep=0
 while cur:
  print('outer',cap_clip,dep,len(cur),len(st),flush=True)
  nxt=[]
  for R,Y,g,S in cur:
   for i,(F,C0) in enumerate(C):
    h=int(i not in (0,9))
    if g+h>1:continue
    W=(plus(R,F),addcut(Y,C0,cap_clip),g+h,S|(3 if h else 1 if i==0 else 2))
    if W not in st:st[W]=st[R,Y,g,S]+(i,);nxt.append(W)
  cur=nxt
  dep+=1
 return st
st=outer(4)
E0='0112122112212110'; F0='51627392d3'
F1='23325162738392a1c2d3f1'; E1='0112222222222110'
targets=[(F,E)for F,E in M if (F0,E0)==(''.join(hex(a)[2:]+str(b) for a,b in sorted(F)),''.join(map(str,E))) or (F1,E1)==(''.join(hex(a)[2:]+str(b) for a,b in sorted(F)),''.join(map(str,E)))]
assert len(targets)==2
def co(A,B):
 return tuple(min(2,min(A[2*L+j]+B[2*j+R]for j in range(2)))for L,R in product(range(2),repeat=2))
def E_cut(X,E,Y):
 return tuple(min(co(co(X[4*m:4*m+4],E[4*s:4*s+4]),Y[4*m:4*m+4])[i]for m in range(4))for s in range(4)for i in range(4))
def E_col(A,F,B):
 # A enters at normalized S-left edge A. B generated in reverse in the diagram
 # from S-right to the original center, so normalize its entry at the final hue.
 n=set()
 for l,p in A:
  for z,q in F:
   c=act(q,p)
   for r,h in B:
    for b in (1,2,3):
     if act(h,b)==c and pp(b,r)==l:n.add((pp(p,z),b))
 return frozenset(n)
seen={(frozenset({(0,1)}),D):()}
cur=list(seen)
while cur:
 nxt=[]
 for R,W in cur:
  for i,(G,H) in enumerate(C):
   S=(plus(R,G),addcut(W,H,2))
   if S not in seen:seen[S]=seen[R,W]+(i,);nxt.append(S)
 cur=nxt

assert len(st)==90
assert len(seen)==32
G0=('51627392a1d3f1','0112122112212110')
G1=('627392a1d3f1','0112122112212110')
W=(F1,E1)
def encode(F,E):
 return ''.join(hex(a)[2:]+str(b) for a,b in sorted(F)),''.join(map(str,E))
def transpose(A):
 return tuple(A[4*k+i]for k in range(4)for i in (0,2,1,3))
for F,E in sorted(targets,key=lambda u:len(u[0])):
 T=set(); n=0
 for (A,X,a,m),(B,Y,b,p) in product(st,repeat=2):
  if a+b>1 or (m|p)!=3:continue
  if any(X[4*k]+Y[4*k]<4 for k in (1,2,3)):continue
  n+=1
  T.add(encode(E_col(A,F,B),E_cut(X,E,transpose(Y))))
 assert n==3407
 assert T==({G0,G1} if len(F)==5 else {W})
 print('two-label target',len(F),'retained',n)
 for f,c in sorted(T):print(f,c)
 # Two or more mono forks on a single monochromatic label: arbitrary
 # stem hues and load equal to their xor; the binary matrix stabilizes.
 T=set()
 U=frozenset(((1^q),q)for q in (1,2,3))
 X=(0,1,1,2)*2+(2,1,1,0)*2
 T.add(encode(E_col(U,F,U),E_cut(X,E,transpose(X))))
 assert T==({G0} if len(F)==5 else {W})
 print('singleton target',len(F),next(iter(T)))
