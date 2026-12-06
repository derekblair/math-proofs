from pathlib import Path
from random import Random
from itertools import combinations
R=Random(260173208)
E=[list(zip(v[::2],v[1::2])) for line in Path("SK8.txt").read_text().splitlines() if (v:=list(map(int,line.split())))]
assert len(E)==11848 and len({tuple(e) for e in E})==len(E)
def split(G,r):
 N=len(G); P=[-2]*N; P[r]=-1; Q=[r]
 for u in Q:
  for v in G[u]:
   if P[v]==-2:P[v]=u;Q.append(v)
 assert len(Q)==N
 return P
def gamma(G,A,r):
 P=split(G,r); V=set(u for u,p in enumerate(P) if p>=0 and (u,p) in A)
 # Down-arcs u→P[u], choose by actual rooted orientation, independent component traversal.
 D=[[] for _ in G]
 for u in V:p=P[u];D[p].append(u);D[u].append(p)
 out=0; S=set()
 for u in range(len(G)):
  if not D[u] or u in S:continue
  Q=[u]; S.add(u)
  for v in Q:
   for w in D[v]:
    if w not in S:S.add(w);Q.append(w)
  sources=sum(all((w,v) not in A for w in D[v]) for v in Q)
  out+=len(Q)+sources-2
 return out
def orient(e,M):
 G=[[] for _ in range(17)]
 A=set()
 for k,(u,v) in enumerate(e):
  G[u].append(v);G[v].append(u)
  A.add((u,v) if M>>k&1 else (v,u))
 return G,A
pairs=0
for _ in range(1536):
 e=E[R.randrange(len(E))]; mask=R.randrange(1<<16); G,A=orient(e,mask)
 h=[u for u,W in enumerate(G) if len(W)>1]; ih={u:i for i,u in enumerate(h)}
 assert len(h)==9
 GH=[[ih[v] for v in G[u] if v in ih] for u in h]
 for A0 in (A,{(v,u) for u,v in A}):
  AH={(ih[u],ih[v]) for u,v in A0 if u in ih and v in ih}
  I={u:sum(len(G[v])==1 and (v,u) in A0 for v in G[u]) for u in h}
  f={}
  for u in h:
   r=ih[u];P=split(GH,r)
   credit=sum(I[v]>0 and not any(P[j]==i and (j,i) in AH for j in GH[i]) for v,i in ih.items())
   f[u]=gamma(GH,AH,r)+2*sum(I.values())-credit
   assert f[u]==gamma(G,A0,u)
  for x in range(17):
   if x in ih:continue
   u=G[x][0]; w=1+int(sum((v,u) in A0 for v in G[u])>=2)
   change=-w if (x,u) in A0 else 1+int(sum((v,x) in A0 for v in G[x])>=2)
   assert gamma(G,A0,x)==f[u]+change
  pairs+=1
print("INDEPENDENT-HEART-GAMMA-IDENTITIES-PASS",pairs)

def U(n,l):
 if n<=2:return n
 if l==2:return n+int(n in (3,5,7))
 if l==3 and n>=5:return n+1
 c=min([0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31][n],3*(n+l)//2-3)
 if n==13 and l<=4:c=min(c,22)
 if n==12 and l<=5:c=min(c,20)
 if n==11 and l<=6:c=min(c,19)
 return c
def actual_width(G,A):
 Z={}
 for u in range(17):
  for v in G[u]:
   S={v}; Q=[v]
   for a in Q:
    for b in G[a]:
     if b!=u and b not in S:S.add(b);Q.append(b)
   leaves=sum(sum(b in S for b in G[a])==1 for a in S)
   b=len(S);Z[u,v]=(b,2*(U(b,leaves)-b))
 def lane(B):
  p=w=0
  for u,b in sorted(B,reverse=True):p+=b;w=max(w,2*p+u-1)
  return w
 def arm(P):
  nxt=[v for v in G[P[-1]] if v not in P and (P[-1],v) in A]
  n=len(P);X,Y=[],[]
  for i,u in enumerate(P):
   for v in G[u]:
    if v in P:continue
    b,w=Z[u,v]
    if (v,u) in A:X.append((w+i,b))
    else:Y.append((w+n-1-i,b))
  return min([n+lane(X)+lane(Y)]+[arm(P+[v]) for v in nxt])
 return min(arm([r]) for r in range(17))
name=Path("M32-L8-RESIDUE.txt")
if not name.exists() or not name.stat().st_size:name=Path("M32-L8-PILOT-RESIDUE.txt")
D=[tuple(map(int,s.split())) for s in name.read_text().splitlines()]
for s,m in R.sample(D,min(256,len(D))):
 G,A=orient(E[s],m)
 assert min(gamma(G,A,r) for r in range(17))>8
 assert min(gamma(G,{(v,u) for u,v in A},r) for r in range(17))>8
 assert actual_width(G,A)>32
print("INDEPENDENT-DIRECT-RESIDUE-SAMPLE-PASS",min(256,len(D)))

