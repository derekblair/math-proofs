from itertools import combinations
from collections import Counter
L=((0, 1, 4), (0, 1, 5), (0, 2, 5), (0, 2, 6), (0, 3, 6), (0, 3, 7), (0, 4, 7), (1, 3, 5), (1, 3, 6), (1, 4, 6), (2, 4, 6), (2, 4, 7), (2, 5, 7), (3, 5, 7))
p={0: 1, 1: 0, 2: 1, 3: 2, 4: 3, 5: 4, 6: 0, 7: 1, 8: 4, 9: 10, 10: 11, 11: 12, 12: 13, 13: 5}
N={i:{j for j,t in enumerate(L) if len(set(t)&set(s))==2} for i,s in enumerate(L)}
faces=[]
for i in range(8):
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
assert len(validate(H))==42
S={key[v,n] for v in p for n in N[v] if n!=p[v]}
assert len(S)==28
X,_=expand(H,S); NX=validate(X)
XI={x:i for i,x in enumerate(sorted(NX))}
assert len(NX)==98
T=[F for F in X if len(F)==3]
assert len(T)==28 and len(NX)-len(set(sum(T,[])))==14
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
