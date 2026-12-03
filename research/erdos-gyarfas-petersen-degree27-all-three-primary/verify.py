from itertools import product
from pathlib import Path
from collections import deque
E=sorted({tuple(sorted((i,(i+1)%5)))for i in range(5)}|{tuple(sorted((i+5,(i+2)%5+5)))for i in range(5)}|{(i,i+5)for i in range(5)})
T={(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,9)}
adj=[set()for _ in range(10)];Tadj=[set()for _ in range(10)]
for a,b in E:adj[a].add(b);adj[b].add(a)
for a,b in T:Tadj[a].add(b);Tadj[b].add(a)
def autos(P=(),left=frozenset(range(10))):
 if not left:
  yield P;return
 i=len(P)
 for k in sorted(left):
  if all((j in adj[i])==(P[j]in adj[k]) for j in range(i)):
   yield from autos(P+(k,),left-{k})
A=list(autos());assert len(A)==120
chords=[e for e in E if e not in T]
def trans(v,p):
 h={}
 for (a,b),c in zip(chords,v):
  h[p[a],p[b]]=c;h[p[b],p[a]]=-c
 V={0:0};todo=deque([0])
 while todo:
  a=todo.popleft()
  for b in Tadj[a]:
   if b not in V:V[b]=V[a]+h.get((a,b),0);todo.append(b)
 return tuple((V[a]+h.get((a,b),0)-V[b])%3 for a,b in chords)
P=set(product(range(3),repeat=6));P.discard((0,)*6);R=[]
while P:
 w=min(P);O={tuple((e*z)%3 for z in trans(w,p))for e in (1,-1)for p in A}
 R.append(w);P-=O
def edges(v):
 L=dict(zip(chords,v))
 return [(3*a+s,3*b+(s+L.get((a,b),0))%3) for a,b in E for s in range(3)]
def weighted(H):
 Y={}
 for a,b in H:Y.setdefault(a,set()).add(b);Y.setdefault(b,set()).add(a)
 V=sorted(x for x,e in Y.items()if len(e)>2);D=[]
 for a in V:
  for b in Y[a]:
   u,v=a,b;P=[a,b]
   while len(Y[v])==2:
    u,v=v,next(x for x in Y[v]if x!=u);P.append(v)
   if a<v:D.append(((V.index(a),V.index(v),len(P)-1),P))
 D.sort(key=lambda x:x[0])
 p=list(range(len(V)));j=0
 def find(a):
  while p[a]!=a:a=p[a]
  return a
 R=[];T0=[[]for _ in V]
 for (a,b,w),Q in D:
  x,y=find(a),find(b)
  if x!=y:
   p[x]=y;T0[a].append((b,Q));T0[b].append((a,Q[::-1]))
   R.append((a,b,w,-1,Q))
  else:
   R.append((a,b,w,j,Q));j+=1
 def path(a,b):
  Q=deque([(a,[V[a]],-1)])
  while Q:
   u,R,z=Q.popleft()
   if u==b:return R
   for v,S in T0[u]:
    if v!=z:Q.append((v,R+S[1:],u))
 circuits=[]
 for a,b,w,j,Q in R:
  if j>=0:circuits.append(Q+path(b,a)[1:-1])
 return [(a,b,w,j)for a,b,w,j,Q in R],circuits
def auts(v):
 voltage={}
 for (a,b),k in zip(chords,v):voltage[a,b]=k;voltage[b,a]=-k
 for p in A:
  for c in (1,2):
   def f(a,b):return voltage.get((p[a],p[b]),0)-c*voltage.get((a,b),0)
   h={0:0};Q=deque([0])
   while Q:
    a=Q.popleft()
    for b in Tadj[a]:
     if b not in h:h[b]=(h[a]+f(a,b))%3;Q.append(b)
   if not all((h[b]-h[a]-f(a,b))%3==0 for a,b in E):continue
   for k in range(3):yield tuple(3*p[a]+(c*s+h[a]+k)%3 for a,s in product(range(10),range(3)))
def chart_rows(v,H):
 G=edges(v)
 q=list(range(30))
 def find(a):
  while q[a]!=a:a=q[a]
  return a
 g={};j=0
 for a,b in G:
  x,y=find(a),find(b)
  if x!=y:q[x]=y;k=-1
  else:k=j;j+=1
  g[a,b]=(k,1);g[b,a]=(k,-1)
 assert j==16
 W,F=weighted(H)
 z=[]
 for p in auts(v):
  C=[]
  for Q in F:
   S=[0]*16;Q=[p[i]for i in Q]
   for a,b in zip(Q,Q[1:]+Q[:1]):
    k,s=g[a,b]
    if k>=0:S[k]=(S[k]+s)%3
   C.append(tuple(S))
  z.append(tuple(C))
 return W,sorted(set(z))
def include(s,R,b):
 s={i:list(v)for i,v in s}
 for row,k in zip(R,b):
  q=list(row)+[k]
  for j,u in sorted(s.items()):
   if q[j]:
    h=q[j];q=[(x-h*y)%3 for x,y in zip(q,u)]
  i=next((i for i,v in enumerate(q[:-1])if v),None)
  if i is None:
   if q[-1]:return None
   continue
  q=[q[i]*x%3 for x in q]
  for j,u in s.items():
   if u[i]:
    h=u[i];s[j]=[(x-h*y)%3 for x,y in zip(u,q)]
  s[i]=q
 return tuple((i,tuple(z))for i,z in sorted(s.items()))
def solve(R,B,cap=200000):
 Q={()}
 for k,J in enumerate(R):
  Q={T for s in Q for b in B if (T:=include(s,J,b)) is not None}
  print(k,len(Q),sorted(set(map(len,Q))),flush=True)
  if not Q or len(Q)>cap:break
 return Q
def add_chord_tags(E,n):
 P=list(range(n));k=0
 def root(i):
  while P[i]!=i:i=P[i]
  return i
 R=[]
 for a,b,w in E:
  x,y=root(a),root(b)
  if x==y:j=k;k+=1
  else:j=-1;P[x]=y
  R.append((a,b,w,j))
 return R,k
def lift(E,v):
 return [(3*a+s,3*b+(s+(v[k]if k>=0 else 0))%3,w)for a,b,w,k in E for s in range(3)]
def find_cycles(E,n):
 E,k=add_chord_tags(E,n)
 G=[[]for _ in range(n)]
 for j,(a,b,w,z)in enumerate(E):
  G[a].append((b,j,w,z,1));G[b].append((a,j,w,z,-1))
 D=set();v=[0]*k
 def go(a,s,se,last,total,mask,count):
  for u,i,w,z,d in G[a]:
   if i==last:continue
   length=total+w
   if u==s:
    if count>=2 and i>se and length>=4 and length&(length-1)==0:
     R=v[:]
     if z>=0:R[z]=(R[z]+d)%3
     x=next((a for a in R if a),0)
     D.add(tuple(x*a%3 for a in R))
   elif u>s and not(mask>>u&1):
    if z>=0:v[z]=(v[z]+d)%3
    go(u,s,se if se>=0 else i,i,length,mask|1<<u,count+1)
    if z>=0:v[z]=(v[z]-d)%3
 for s in range(n):go(s,s,-1,-1,0,1<<s,1)
 return D,k
def bm(v):
 m=(1,0,0);sz=1
 for a in v:
  m=tuple(m[j]|m[(j-a)%3]<<sz|m[(j-2*a)%3]<<(2*sz)for j in range(3));sz*=3
 return m[0]
import gzip,json
HERE=Path(__file__).resolve().parent
data=json.loads(gzip.decompress((HERE/'charts.json.gz').read_bytes()))
def decode(z,r):
 A=[]
 for i in range(r):A.append(z%3);z//=3
 assert z==0
 return tuple(A)
def verify(E,n,chart):
 E,r=add_chord_tags(E,n);D=set()
 for k,W in chart:
  for root in E[W[0]][:2]:
   a=root;seen=set();s=0;v=[0]*r
   for i in W:
    u,b,w,j=E[i]
    if a in seen or a not in (u,b):break
    seen.add(a);s+=w
    if j>=0:v[j]=(v[j]+(1 if a==u else -1))%3
    a=b if a==u else u
   else:
    if a!=root or s<4 or s&(s-1):continue
    c=next((x for x in v if x),0);V=tuple(c*x%3 for x in v)
    if V==decode(k,r):D.add(V);break
  else:raise AssertionError((k,W))
 # Evaluate on the span of the actual circuit forms, not the full
 # voltage space. Every full voltage restricts to a functional on it.
 B=[]
 for v in sorted(D):
  a=list(v)
  for i,b in B:
   h=a[i];a=[(x-h*y)%3 for x,y in zip(a,b)]
  i=next((i for i,x in enumerate(a)if x),None)
  if i is not None:B.append((i,[a[i]*x%3 for x in a]))
 M=0
 for v in D:
  a=list(v);w=[]
  for i,b in B:
   h=a[i];w.append(h);a=[(x-h*y)%3 for x,y in zip(a,b)]
  assert not any(a)
  M|=bm(w)
 assert M.bit_count()==3**len(B)
def build(v,w):
 G=edges(v);P=list(range(30));j=0;X=[]
 def find(a):
  while P[a]!=a:a=P[a]
  return a
 for a,b in G:
  x,y=find(a),find(b)
  if x!=y:P[x]=y;c=0
  else:c=w[j];j+=1
  for t in range(3):X.append((3*a+t,3*b+(t+c)%3))
 assert j==16
 return X
def gadget(X,F):
 m,A,B,P,Q=F
 assert m>=2 and m&(m-1)==0
 Z={frozenset(e)for e in X}
 assert len(A)==len(B)==2*m and len(set(A+B))==4*m
 assert len(P)>=2 and len(Q)>=2 and len(P)+len(Q)-2==2*m
 assert len(set(P+Q))==len(P+Q)
 assert P[0] in A and Q[0] in A and P[-1] in B and Q[-1] in B
 assert (A.index(P[0])-A.index(Q[0]))%(2*m)==m
 assert (B.index(P[-1])-B.index(Q[-1]))%(2*m)==m
 assert not (set(P[1:-1]+Q[1:-1])&set(A+B))
 for r in (A+A[:1],B+B[:1],P,Q):
  assert all(frozenset(e) in Z for e in zip(r,r[1:]))
for i,row in sorted(data.items()):
 i=int(i);base=R[i];H=row['edges'];assert set(map(tuple,H))<=set(edges(base))
 W,J=chart_rows(base,H);n=max(max(a,b)for a,b,w,k in W)+1;r=len(J[0])
 X=set(edges(base));X|={(b,a)for a,b in X}
 for p in auts(base):assert all((p[a],p[b])in X for a,b in X)
 V=[u for u in product(range(3),repeat=r)if next((x for x in u if x),0)==1]
 assert V==list(map(tuple,row['first']))
 D,k=find_cycles([e[:3]for e in W],n);cov=0
 for d in D:cov|=bm(d)
 assert k==r and cov.bit_count()==3**k
 bad=[];success=0
 assert len(V)==len(row['good'])
 for v,S in zip(V,row['good']):
  if S is None:bad.extend([v,tuple(-x%3 for x in v)])
  else:verify(lift(W,v),3*n,S);success+=1
 P=solve(J,bad)
 expected=set()
 for C in P:
  assert len(C)==16
  expected.add(tuple(q[-1]for j,q in C))
 found={tuple(v):w for v,w in row['last']}
 assert expected==set(found)
 for v,Wit in found.items():gadget(build(base,v),Wit)
 print(i,success,'verified restricted voltages;',len(J),'embeddings;',len(expected),'checked residual graphs',flush=True)
