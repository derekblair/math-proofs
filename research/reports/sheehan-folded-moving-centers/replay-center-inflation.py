from itertools import permutations
from collections import Counter
def cover(p,S):
 n=len(p);I={p[i] for i in S}
 cuts=[]
 for T in (S,I):
  C=set();k=0
  while k<n:
   if k not in T:k+=1;continue
   if k+1 not in T:return False
   C.add(k);k+=2
  cuts.append(C)
 F=list(range(2*n))
 def find(i):
  while F[i]!=i:i=F[i]
  return i
 def edge(i,j):
  u,v=find(i),find(j)
  if u==v:return False
  F[u]=v;return True
 for a in range(2):
  for i in range(n-1):
   if i not in cuts[a] and not edge(a*n+i,a*n+i+1):return False
 for i in S:
  if not edge(i,n+p[i]):return False
 return find(0)!=find(n)
from random import Random
def choose(p):
 n=len(p)
 moved=[i for i in range(n) if p[i]!=i]
 assert moved and len({i%2 for i in moved})==1
 orb={};cycles=[]
 for i in moved:
  if i in orb:continue
  L=[];x=i
  while x not in orb:
   L.append(x);orb[x]=len(cycles);x=p[x]
  cycles.append(sorted(L))
 gap,x,y=min((b-a,a,b) for L in cycles for a,b in zip(L,L[1:]))
 secondary={orb[z] for z in range(x+2,y,2) if z in orb}
 assert orb[x] not in secondary
 assert len(secondary)==sum(z in orb for z in range(x+2,y,2))
 O=set(range(x+2,y,2))
 z=y
 while z!=x:O.add(z);z=p[z]
 for t in secondary:O.update(cycles[t])
 E=set(range(x+1,y,2))|{z+1 for z in O if z<x}|{z-1 for z in O if z>y}
 S=O|E
 assert p[x] in moved and x not in O and y in O
 assert {p[i] for i in S}==((S-{y})|{x})
 assert all(0<=i<n for i in S)
 return S,len(secondary),gap,x,y
def mk(n,I,J):
 p=list(range(n))
 for i,j in zip(I,J):p[i]=j
 return p
def cycle(p,C):
 for a,b in zip(C,C[1:]+C[:1]):p[a]=b
def demo(M,dummy,shuffle):
 n=2*M+1;p=list(range(n));cycle(p,[0,2,2*M])
 cand=[1]+[2*i-1 for i in (dummy[1:]+[M])]
 shuffle(cand)
 cycle(p,cand)
 S={1,2,2*M}|{2*i for i in dummy}|{2*i-1 for i in dummy+[M]}
 assert cover(p,S),(M,dummy,p,S)
 return len(cand)
R=Random(14)
for M in range(3,125):
 for d in (1,(M-1)//2,M-2):
  D=sorted(R.sample(range(2,M),d))
  assert demo(M,D,R.shuffle)==d+1
ng=multi=0;mx=0
for _ in range(7000):
 n=R.randint(15,140);par=R.randrange(2)
 I=list(range(par,n,2));M=sorted(R.sample(I,R.randint(2,len(I)//2)))
 J=M.copy();R.shuffle(J);p=mk(n,M,J)
 if M==J:continue
 S,_,_,x,y=choose(p)
 O={i for i in S if i%2==par}
 L=sorted(i for i in O if i<x);U=sorted(i for i in O if i>y)
 D=[i for i in I if p[i]==i and i not in O and (len(L)>0 and L[0]<i<x or len(U)>0 and y<i<U[-1])]
 if not D:continue
 D=sorted(R.sample(D,R.randint(1,len(D))));O.update(D)
 L=sorted(i for i in O if i<x);U=sorted(i for i in O if i>y)
 assert L[0] not in D if L else True
 assert U[-1] not in D if U else True
 E={i+1 for i in L}|{i-1 for i in U}|set(range(x+1,y,2))
 Dl={a+1 for a,b in zip(L,L[1:]) if b in D}
 Du={b-1 for a,b in zip(U,U[1:]) if a in D}
 assert len(Dl|Du)==len(D)
 other=sorted(E-(Dl|Du));ngrp=R.randint(1,min(len(other),len(D)))
 seeds=R.sample(other,ngrp)
 cfg=[[i] for i in seeds]
 for i,v in enumerate(sorted(Dl|Du)):cfg[i%ngrp].append(v)
 for c in cfg:R.shuffle(c);cycle(p,c)
 assert {p[e] for e in E}==E
 assert cover(p,O|E),(n,p,sorted(O|E),D)
 ng+=1;multi+=ngrp>1;mx=max(mx,max(map(len,cfg)))
print('366 explicit arbitrary-width cases,',ng,'random witnesses,',multi,'with >1 moving center orbit; random max orbit',mx)
