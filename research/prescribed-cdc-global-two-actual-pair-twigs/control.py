from collections import defaultdict,deque
from itertools import product
from functools import cache

# Twenty shaft sites.  Its merged word has four copies of every
# surviving mark.  One of the four merged-0 sites is genuinely label 1.
word=[0,2,3,4,5]*4;word[0]=1
A=(((0,1),(0,(0,1))),((1,0),(1,(1,0))))
B=(((1,0),(1,(0,1))),((0,1),(0,(1,0))))
def fixture(left,right,merge=False):
 E=[];M={};n=len(word);tracks=[]
 def before(a,b):
  E.append((a,b));return len(E)-1
 def new(t,p):
  nonlocal n
  x=n;n+=1;idx=before(p,x)
  if isinstance(t,int):M[x]=0 if merge and t==1 else t;return idx,x
  new(t[0],x);new(t[1],x);return idx,x
 K=[before(i,i+1) for i in range(len(word)-1)]
 W=[new(a,i)[0] for i,a in enumerate(word)]
 for tree,i in ((left,0),(right,len(word)-1)):
  k=len(E)
  s,v=new(tree,i)
  tracks.append((s,v,tuple(range(k+1,len(E)))))
 return E,M,K,W,tracks
def mark_cut(E,M,z):
 G=defaultdict(list)
 for a,b in E:G[a].append(b);G[b].append(a)
 def f(a, p):
  if a in M:return (999,0) if (z>>M[a])&1 else (0,999)
  F=[f(b,a) for b in G[a] if b!=p]
  return (sum(min(x,y+1) for x,y in F),sum(min(x+1,y) for x,y in F))
 return min(f(0,-1))
def loads(E,M,C):
 Y=defaultdict(int)
 for (a,b),c in zip(E,C):
  Y[M[a]+1000 if a in M else a]^=c
  Y[M[b]+1000 if b in M else b]^=c
 return Y

original=fixture(A,B)
synthetic=fixture((0,1),(0,1))
merged_orig=fixture(A,B,True)
merged_coll=fixture(0,0,True)
assert min(mark_cut(*original[:2],z) for z in range(1,63))>=4
assert mark_cut(*synthetic[:2],2)==3
for z in range(1,63):
 if z&2 or z==61:continue
 assert mark_cut(*merged_orig[:2],z)==mark_cut(*merged_coll[:2],z)>=4

E,M,K,W,tracks=synthetic
C=[0]*len(E)
for j,k in enumerate(K):C[k]=3 if j%2==0 else 1
for k in W:C[k]=2
for j,(s,_,ch) in enumerate(tracks):
 C[s]=1
 C[ch[0]]=3-j
 C[ch[1]]=2+j
assert all(C)
L=loads(E,M,C)
a,b=1000,1001
assert L[a]==L[b]==3 and not any(l for x,l in L.items() if x not in (a,b))
def toggle(j):
 (_,_,(x,y))=tracks[j];C[x],C[y]=C[y],C[x]
toggle(0);d,c=2,1
assert loads(E,M,C)[a]==loads(E,M,C)[b]==d
Q=defaultdict(list)
for k,(x,y) in enumerate(E):
 if C[k] not in (c,d):continue
 x=M[x]+1000 if x in M else x
 y=M[y]+1000 if y in M else y
 Q[x].append((y,k));Q[y].append((x,k))
P=deque([a]);prev={a:None}
while P:
 x=P.popleft()
 for y,k in Q[x]:
  if y not in prev:prev[y]=(x,k);P.append(y)
assert b in prev
v=b;S=set()
while v!=a:
 v,k=prev[v];S.add(k)
assert any(s not in S for s,_,_ in tracks)
for k in S:C[k]^=c^d
assert loads(E,M,C)[a]==loads(E,M,C)[b]==c
toggle(next(i for i,(s,_,_) in enumerate(tracks) if s not in S))
assert not any(loads(E,M,C).values())
@cache
def code(t,c):
 if isinstance(t,int):return {c if t==0 else 0:()}
 out={}
 for a in (1,2,3):
  if a==c:continue
  b=a^c
  for x,L in code(t[0],a).items():
   for y,R in code(t[1],b).items():out[x^y]=(a,)+L+(b,)+R
 return out
OE,OM,OK,OW,OT=original
D=[0]*len(OE)
for j,k in enumerate(OK):D[k]=C[K[j]]
for j,k in enumerate(OW):D[k]=C[W[j]]
for t,old,new in zip((A,B),tracks,OT):
 s,_,(a0,b0)=old;q,_,Z=new
 D[q]=C[s]
 v=code(t,C[s])[C[a0]]
 assert len(v)==len(Z)
 for k,x in zip(Z,v):D[k]=x
assert all(D) and not any(loads(OE,OM,D).values())
print('literal original robust six; synthetic explicitly nonrobust cut3; hard double-twig path repair gives physical six-flow')

# Exact undirected unit-capacity families, indexed by physical edges.
def paths(E,M,t):
 ed=[(1000+M[a] if a in M else a,1000+M[b] if b in M else b) for a,b in E]
 out=defaultdict(list)
 for k,(a,b) in enumerate(ed):out[a].append((b,k,1));out[b].append((a,k,-1))
 c=[0]*len(E)
 def bfs(allowed):
  Q=deque([1000]); p={1000:None}
  while Q and 1000+t not in p:
   a=Q.popleft()
   for b,k,d in out[a]:
    if b not in p and allowed(k,d):p[b]=(a,k,d);Q.append(b)
  assert 1000+t in p
  f=[];v=1000+t
  while v!=1000:
   v,k,d=p[v];f.append((k,d))
  return list(reversed(f))
 for _ in range(4):
  for k,d in bfs(lambda k,d:c[k]*d<1):c[k]+=d
 F=[]
 for _ in range(4):
  v=bfs(lambda k,d:c[k]*d>0);F.append(v)
  for k,d in v:c[k]-=d
 return F
def check_paths(E,M,t,F):
 used=set();Nm=0
 for W in F:
  z=1000;q={z};bases=[]
  for k,d in W:
   assert k not in used;used.add(k)
   w=E[k] if d==1 else E[k][::-1]
   a,b=(1000+M[x] if x in M else x for x in w)
   assert a==z and b not in q
   z=b;q.add(z)
   if a>=1000 or b>=1000:bases.append(k)
  assert z==1000+t and len(bases)<=10
  Nm+=len(bases)
 return Nm

families={i:paths(OE,OM,i) for i in range(1,6)}
assert sum(check_paths(OE,OM,t,F) for t,F in families.items())<=200
# Three mark-cut preserving shaft additions/deletions, with actual global
# flow checks. Insertion is the inverse extension of the kernel deletion.
for w in ((0,0),(1,5,1,5),(0,1,2,3,4,5)*2):
 k=next(k for k in OK if sum(any(any(i==k for i,d in W) for W in f) for f in families.values())>=2)
 a,b=OE[k];c=D[k]
 e=[x for j,x in enumerate(OE) if j!=k]
 q=[x for j,x in enumerate(D) if j!=k]
 m=OM.copy();n=max(max(x,y) for x,y in e)+1
 h=next(h for h in (1,2,3) if h!=c)
 u=a;chain=[];offs=[]
 for j,r in enumerate(w):
  v=n;n+=2;chain.append(len(e));e.append((u,v));q.append(c if j%2==0 else h)
  offs.append(len(e));e.append((v,v+1));q.append(c^h);m[v+1]=r;u=v
 chain.append(len(e));e.append((u,b));q.append(c)
 assert not any(loads(e,m,q).values())
 assert min(mark_cut(e,m,z) for z in range(1,63))>=4
 protected=set()
 for t,F in families.items():
  Fnew=[]
  for W in F:
   P=[]
   for i,d in W:
    if i!=k:P.append((i-(i>k),d))
    else:P.extend((j,d) for j in chain[::d])
   Fnew.append(P);protected.update(i for i,d in P)
  check_paths(e,m,t,Fnew)
 assert not protected.intersection(offs)

print('three explicit even-label shaft inverse extensions checked against all original six-mark cuts')
