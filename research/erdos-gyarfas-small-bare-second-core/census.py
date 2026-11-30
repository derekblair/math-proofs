from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
G6=[()]
G7=[((0,1),(0,2),(1,2)),((0,1),(0,2),(0,3)),((0,1),(1,2),(2,3)),((0,1),(1,2),(3,4)),((0,1),(2,3),(4,5))]
def emb(n,missing):
 V=range(n); E=set(combinations(V,2))-set(missing)
 A=[F for F in combinations(V,3) if all(e in E for e in combinations(F,2))]
 AE=[set(combinations(x,2)) for x in A]
 ES={e:{i for i,X in enumerate(AE) if e in X} for e in E}
 def rec(need,S):
  if not need:yield tuple(A[i] for i in sorted(S));return
  E0=set(need); options=[]
  for e in need:
   L=[i for i in ES[e] if i not in S and AE[i]<=E0]
   if len(L)<need[e]:return
   options.append((len(L)-need[e],e,L))
  _,e,L=min(options)
  for J in combinations(L,need[e]):
   c=Counter(x for f in J for x in AE[f])
   if any(c[x]>need[x] for x in c):continue
   D={x:y-c[x] for x,y in need.items() if y-c[x]}
   yield from rec(D,S|set(J))
 def link(fs,v):
  L=[tuple(x for x in F if x!=v) for F in fs if v in F]
  hits=set().union(*map(set,L)); Seen={min(hits)}
  while (y:=Seen|{w for e in L if set(e)&Seen for w in e})!=Seen:Seen=y
  return Seen==hits
 C=list(rec({x:2 for x in E},set()))
 valid=[x for x in C if all(link(x,v) for v in V)]
 GG=[p for p in permutations(V) if {tuple(sorted((p[x],p[y]))) for x,y in missing}==set(missing)]
 def canon(F):return min(tuple(sorted(tuple(sorted(p[v] for v in t)) for t in F)) for p in GG)
 return len(A),len(C),len(valid),sorted({canon(S) for S in valid})
@lru_cache(None)
def allowed(d,u,s,face):
 if face and d==3 and s==0:return ()
 m=d-u-s
 return tuple(k for k in range(s+1) if not any(d+m+2*s+k<=a<=d+2*m+6*s for a in (4,8,16,32)))
def slots(Fs,n):
 N={i:{j for j,q in enumerate(Fs) if len(set(q)&set(F))==2} for i,F in enumerate(Fs)}
 assert all(len(xs)==3 for xs in N.values())
 def canon(R):return min(tuple(R),tuple(R[:1]+R[:0:-1]))
 faces=set()
 for x in range(n):
  C={j for j,F in enumerate(Fs) if x in F}
  a=min(C); R=[a,min(N[a]&C)]
  while len(R)<len(C):R.append(next(v for v in N[R[-1]]&C if v not in R))
  assert a in N[R[-1]]
  faces.add(canon(R))
 others=[]
 for a in N:
  def rec(R):
   if len(R)>=3 and a in N[R[-1]] and R[1]<R[-1] and tuple(R) not in faces:
    others.append(tuple(R))
   for v in sorted(N[R[-1]]):
    if v>a and v not in R:rec(R+[v])
  rec([a])
 def mask(C):return sum(1<<i for i in C)
 return N,[(C,mask(C)) for C in sorted(faces)],[(C,mask(C)) for C in others]
def color(Fs,n):
 N,FF,NF=slots(Fs,n); Nc=len(N); stats=Counter(); witnesses=[]
 for U0 in combinations(N,2):
  U=sum(1<<v for v in U0)
  A=((1<<Nc)-1)^U; S=A
  while True:
   stats['raw supports']+=1
   def ks(X,face):C,mask=X;return allowed(len(C),(mask&U).bit_count(),(mask&S).bit_count(),face)
   if all(ks(X,True) for X in FF):
    stats['facial supports']+=1
    bad=next((C for C,mask in NF if not ks((C,mask),False)),None)
    if bad is None:stats['cycle supports']+=1
    else:
     bmask=sum(1<<i for i in bad)
     witnesses.append((U0,tuple(v for v in N if (S>>v)&1),bad,(bmask&U).bit_count(),(bmask&S).bit_count()))
   if S==0:break
   S=(S-1)&A
 return stats,witnesses
rows=[]
for n,G in [(6,G6),(7,G7)]:
 for D in G:
  A,B,C,SS=emb(n,D)
  rows.append((A,B,C,len(SS)))
  print(n,D,A,B,C,len(SS))
  for S in SS:
   print('facets',S)
   c,w=color(S,n);print(c)
   assert c['cycle supports']==0
   assert c['facial supports']==(4 if D==G7[3] else 0)
   assert c['raw supports']==(11520 if n==6 else 67584)
   for witness in w:print('rejected bare/S support and cycle with U,S counts:',witness)
assert rows==[(20,12,12,1),(22,6,6,1),(23,6,6,1),(22,6,0,0),(21,2,2,1),(20,4,0,0)]
