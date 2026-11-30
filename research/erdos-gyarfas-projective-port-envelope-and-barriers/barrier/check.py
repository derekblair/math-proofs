from itertools import combinations,permutations,product
from collections import Counter
V=range(6); E=set(combinations(V,2)); A=list(combinations(V,3))
covers=[]
for fs in combinations(A,10):
 c=Counter(e for F in fs for e in combinations(F,2))
 if set(c)==E and all(t==2 for t in c.values()):covers.append(fs)
def act(fs,g):return tuple(sorted(tuple(sorted(g[x] for x in F)) for F in fs))
F=covers[0]; S6=list(permutations(V)); orb={act(F,g) for g in S6}
assert set(covers)==orb
G=[g for g in S6 if act(F,g)==F]
assert len(G)==60 and len({tuple(sorted(g[i] for i in F[0])) for g in G})==10
print('covers',len(covers),'aut',len(G),'face orbit 10')
r=F[0]; ins=tuple(tuple(sorted((6,)+e)) for e in combinations(r,2)); L=tuple(sorted(F[1:]+ins))
N={i:set(j for j in range(len(L)) if len(set(L[i])&set(L[j]))==2) for i in range(len(L))}
P=[L.index(e) for e in ins];assert len(P)==3 and all(set(P)-{p}<=N[p] for p in P)
assert all(len(v)==3 for v in N.values())
def cycles(n):
 for s in N:
  def r(p):
   if len(p)==n:
    if s in N[p[-1]] and p[1]<p[-1]:yield p
   else:
    for v in N[p[-1]]:
     if v>s and v not in p:yield from r(p+(v,))
  yield from r((s,))
allc=[(n,c) for n in range(3,9) for c in cycles(n)]
for ordinary in P:
 S=set(N)-{ordinary}
 fixed={i:next(iter(N[i]-set(P))) for i in P if i!=ordinary}
 ports=sorted(S-set(fixed))
 controls=0;alive=[]
 for choices in product(*(sorted(N[i]) for i in ports)):
  D=fixed|dict(zip(ports,choices))
  ok=True
  for n,c in allc:
   vs=[i for i in c if i in S]
   z=sum(D[i] not in (c[j-1],c[(j+1)%n]) for j,i in enumerate(c) if i in S)
   if any(n+2*len(vs)+z<=target<=n+6*len(vs) for target in (4,8,16)):
    ok=False;break
  if ok:alive.append(tuple(sorted(D.items())))
 assert len(alive)==16
 print(ordinary,'cycles',Counter(n for n,c in allc),'survivors',len(alive),alive[:1])
# A literal control rebuilding both rounds as cellular maps.
p={0:1,2:3,3:2,4:5,5:9,6:7,7:6,8:10,9:5,10:11,11:10}
O=1
faces=[]
for i in range(7):
 A={j for j,F in enumerate(L) if i in F}
 cur=[min(A),min(N[min(A)]&A)]
 while len(cur)<len(A):cur.append(next(j for j in N[cur[-1]]&A if j not in cur))
 assert cur[0] in N[cur[-1]]
 faces.append(cur)
def validate(faces):
 es=Counter(); N={}
 for F in faces:
  assert len(F)>=3 and len(F)==len(set(F))
  for u,v in zip(F,F[1:]+F[:1]):
   e=tuple(sorted((u,v))); es[e]+=1
   N.setdefault(u,set()).add(v); N.setdefault(v,set()).add(u)
 assert all(k==2 for k in es.values())
 assert all(len(x)==3 for x in N.values())
 assert len(faces)-len(es)+len(N)==1
 W={min(N)}
 while (Y:=W|set().union(*(N[v] for v in W)))!=W:W=Y
 assert len(W)==len(N)
 for F,G in combinations(faces,2):
  U=set(F)&set(G)
  assert len(U)<=2
  if len(U)==2:
   e=tuple(sorted(U))
   for H in (F,G):assert any(tuple(sorted(x))==e for x in zip(H,H[1:]+H[:1]))
 for u,ne in N.items():
  lk=[{F[F.index(u)-1],F[(F.index(u)+1)%len(F)]} for F in faces if u in F]
  assert {tuple(sorted(z)) for z in lk}==set(combinations(sorted(ne),2))
 return N
def expand(Fs,S):
 N=validate(Fs)
 key={}; k=max(N)+1
 for i in sorted(S):
  for j in sorted(N[i]):key[i,j]=k;k+=1
 def route(i,h,j):return [key[i,h],key[i,j]] if i in S else [i]
 G=[]
 for F in Fs:
  G.append(sum((route(v,F[i-1],F[(i+1)%len(F)]) for i,v in enumerate(F)),[]))
 G += [[key[v,n] for n in sorted(N[v])] for v in sorted(S)]
 return G,key
H,key=expand(faces,p)
assert len(validate(H))==34
S={key[v,n] for v in p for n in N[v] if n!=p[v]}
assert len(S)==22
X,_=expand(H,S); NX=validate(X)
XI={x:i for i,x in enumerate(sorted(NX))}
assert len(NX)==78
T=[F for F in X if len(F)==3]
assert len(T)==22 and len(NX)-len(set(sum(T,[])))==12
def find(k):
 for s in NX:
  def r(p,vis):
   if len(p)==k:return p if s in NX[p[-1]] else None
   for v in NX[p[-1]]:
    if v>s and not (vis>>XI[v])&1:
     z=r(p+(v,),vis|1<<XI[v])
     if z:return z
  z=r((s,),1<<XI[s])
  if z:return z
assert all(find(k) is None for k in (4,8,16))
z=find(32);assert z
print('literal order',len(NX),'unmarked',len(NX)-3*len(T),'facial lengths',sorted(map(len,X)))
print('literal C32',z)
