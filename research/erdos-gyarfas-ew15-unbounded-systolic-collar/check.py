from itertools import combinations
from collections import Counter,defaultdict
L=22; N=2*L
def A(i):return 88+i%L
def B(i):return 110+i%L
def U(i):return i%N
def D(i):return N+i%N
def ed(f):return tuple(tuple(sorted((u,v))) for u,v in zip(f,f[1:]+f[:1]))
F=[tuple(A(i) for i in range(L)),tuple(B(i) for i in range(L))]
for i in range(L):
 F.extend([(A(i),A(i+1),U(2*i+2),U(2*i+1),U(2*i)),
           (B(i),B(i+1),D(2*i+2),D(2*i+1),D(2*i))])
 F.append((U(2*i+1),U(2*i+2),U(2*i+3),D(2*i+3),D(2*i+2),D(2*i+1)))
tau={p:q for i in range(N) for p,q in ((U(i),D(i+L)),(D(i),U(i+L)))}
tau.update({p:q for i in range(L) for p,q in ((A(i),B(i+L//2)),(B(i),A(i+L//2)))})
g={v:set() for v in tau}
def edges(F):return Counter(e for f in F for e in ed(f))
def adj(e):
 g={}
 for a,b in e:g.setdefault(a,set()).add(b);g.setdefault(b,set()).add(a)
 return g
def reach(g,s,skip=()):
 Q=[s];V={s}
 for x in Q:
  for y in sorted(g[x]):
   if y not in V and y not in skip:V.add(y);Q.append(y)
 return V
def orient(f):
 seq=[]
 for a in (f,f[::-1]):
  for i in range(len(a)):seq.append(a[i:]+a[:i])
 return min(seq)
def oriented(F,t):
 B=defaultdict(list); loc={}
 for i,f in enumerate(F):
  loc[orient(f)]=i
  for u,v in zip(f,f[1:]+f[:1]):
   B[tuple(sorted((u,v)))].append((i,int(u>v)))
 assert len(loc)==len(F)
 N=defaultdict(list)
 for (i,a),(j,b) in B.values():
  k=1^a^b
  N[i].append((j,k));N[j].append((i,k))
 S={0:0};Q=[0]
 for i in Q:
  for j,k in N[i]:
   w=S[i]^k
   if j not in S:S[j]=w;Q.append(j)
   assert S[j]==w
 assert len(S)==len(F)
 for i,f in enumerate(F):
  m=tuple(t[v] for v in f); j=loc[orient(m)]; n=F[j]
  rev=n[::-1]
  if any(n[k:]+n[:k]==m for k in range(len(n))):d=0
  else:
   assert any(rev[k:]+rev[:k]==m for k in range(len(n)))
   d=1
  assert S[i]^S[j]^d==1
def manifold(F,target):
 E=edges(F); assert set(E.values())=={2}
 H=adj(E);assert all(len(H[v])==3 for v in H)
 assert len(reach(H,min(H)))==len(H)
 assert len(H)-len(E)+len(F)==target
 # Verify edges and links, not merely Euler number.
 for v in H:
  link=[]
  for f in F:
   if v not in f:continue
   assert f.count(v)==1
   i=f.index(v);a,b=f[i-1],f[(i+1)%len(f)];link.append(tuple(sorted((a,b))))
  assert set(link)==set(combinations(sorted(H[v]),2)) and len(link)==3
 return E,H
E,H=manifold(F,2)
oriented(F,tau)
assert set(tau)==set(H) and all(tau[tau[v]]==v and tau[v]!=v for v in H)
SF={orient(f) for f in F};assert len(SF)==len(F)
assert all((f2:=orient(tuple(tau[v] for v in f))) in SF and orient(f)!=f2 for f in F)
assert all(tuple(sorted((tau[u],tau[v]))) in E and {u,v}!={tau[u],tau[v]} for u,v in E)
rep=lambda x:min(x,tau[x])
Q=sorted({orient(tuple(map(rep,f))) for f in F})
assert len(Q)==len(F)//2
eq,G=manifold(Q,1);assert len(G)==len(H)//2 and len(eq)==len(E)//2
assert all(len(f)==len(set(f)) for f in Q)
assert all({rep(y) for y in H[x]}==G[rep(x)] for x in H)
for x,y in combinations(Q,2):
 I=set(x)&set(y)
 assert len(I)<=1 or len(I)==2 and tuple(sorted(I)) in set(ed(x))&set(ed(y))
for r in (0,1,2):
 for S in combinations(sorted(G),r):
  assert len(reach(G,next(v for v in sorted(G) if v not in S),S))==len(G)-r
print('sphere/quotient',len(H),len(E),len(F),len(G),len(eq),len(Q),'oriented cover, polyhedral links/intersections/3-connectivity pass')
def bfs(s):
 q=[s];P={s:None};d={s:0}
 for v in q:
  for w in sorted(H[v]):
   if w not in P:P[w]=v;d[w]=d[v]+1;q.append(w)
 x=tau[s];route=[]
 while x is not None:route.append(x);x=P[x]
 return d[tau[s]],tuple(reversed(route))
S=Counter(bfs(x)[0] for x in H)
assert min(S)==15
path=min(bfs(x)[1] for x in H if bfs(x)[0]==15)
C=tuple(rep(x) for x in path[:-1])
assert len(set(C))==15 and rep(path[-1])==C[0]
assert all(len(set(C)&G[v])==2 for v in C)
print('antipodal BFS spectrum',dict(sorted(S.items())),'lift',path,'base rim',C)
print('initial lengths meeting rim',sorted(len(f) for f in Q if set(f)&set(C)))
def trunc(F,tau,freeze):
 G=adj(edges(F));q=max(G)+1;port={}
 for u in sorted(G):
  if u in freeze:continue
  for v in sorted(G[u]):
   port[u,v]=q;q+=1
 U=[]
 for f in F:
  W=[]
  for i,v in enumerate(f):
   W.extend((v,) if v in freeze else (port[v,f[i-1]],port[v,f[(i+1)%len(f)]]))
  U.append(tuple(W))
 for u in sorted(G):
  if u not in freeze:U.append(tuple(port[u,v] for v in sorted(G[u])))
 t={u:tau[u] for u in freeze}
 t.update({a:port[tau[u],tau[v]] for (u,v),a in port.items()})
 return U,t
C0=set(C);freeze=set(path)|{tau[x] for x in path}
base=sorted((len(f),len(set(f)&C0)) for f in Q if set(f)&C0)
assert all(n>c for n,c in base)
for k in (1,2):
 F,tau=trunc(F,tau,freeze)
 E,H=manifold(F,2); oriented(F,tau); F0={orient(f) for f in F}
 assert all(tau[tau[v]]==v and tau[v]!=v for v in H)
 assert all((f2:=orient(tuple(tau[v] for v in f))) in F0 and orient(f)!=f2 for f in F)
 assert all(tuple(sorted((tau[u],tau[v]))) in E and {u,v}!={tau[u],tau[v]} for u,v in E)
 Q=sorted({orient(tuple(map(rep,f))) for f in F})
 assert len(Q)==len(F)//2
 eq,G=manifold(Q,1);assert len(G)==len(H)//2 and len(eq)==len(E)//2
 assert all({rep(y) for y in H[x]}==G[rep(x)] for x in H)
 for x,y in combinations(Q,2):
  I=set(x)&set(y)
  assert len(I)<=1 or len(I)==2 and tuple(sorted(I)) in set(ed(x))&set(ed(y))
 lens=sorted((len(f),len(set(f)&C0)) for f in Q if set(f)&C0)
 assert lens==sorted((c+2**k*(n-c),c) for n,c in base)
 dy=Counter(bfs(x)[0] for x in H)
 assert {x for x in H if bfs(x)[0]<=15}==freeze and len(freeze)==30
 print('step',k,'n',len(G),'incident lengths',sorted(n for n,c in lens),'ew',min(dy),
       'mate distance 15 count',dy[15])
