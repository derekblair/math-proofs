from geom import *
from glue import extend
from collections import Counter,defaultdict
T=(9,8,7);R=[(0,1,2),(0,1,2)]
G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(T)},{0},T)
p0=C[0];p1,=(F[0]&F[1])-{p0}
P=[p0,p1]
while len(P)<9:
 x,=(G[P[-1]]&F[0])-set(P)
 P.append(x)
assert P[0] in G[P[-1]]
Q=set()
for w in product('BO',repeat=9):
 if w[0]!='O' or w[-1]!='B':continue
 starts=[i for i,x in enumerate(w) if x=='O' and w[i-1]=='B']
 if len(starts)<2:continue
 lens={i:next(j for j in range(1,10) if w[(i+j)%9]=='B') for i in starts}
 if 2 in lens.values():continue
 eligible=[i for i in range(9) if w[i-1]==w[i]=='O']
 for m in combinations(eligible,3):
  good=[i for i,k in lens.items() if len(set(m)&{(i+j)%9 for j in range(1,k)})>=2]
  assert good
  if 0 in good:Q.add((lens[0],m))
assert len(Q)==24
print('fragmented marked patterns',len(Q),sorted(Counter(k for k,m in Q).items()),flush=True)
for k in sorted({k for k,m in Q}):
 K=defaultdict(Counter);S=Counter()
 for marks in sorted(m for j,m in Q if j==k):
  M0=sum(1<<P[i] for i in marks)
  need=1-(1 in marks)
  for extra in combinations(F[1]-(F[0]|F[2]), need):
   M=M0|sum(1<<v for v in extra)
   if any(target(d,(b&M).bit_count()) for b,d in cycles(G)):continue
   def walk(G,F,M,last,prev,j):
    if j==k:
     if k==8:
      corner=P[k]
      if corner not in F[2]:return
      S['survive']+=1
      return
     def fin(G,F,M,E):S['survive']+=1
     corner,=(F[0]&F[last])-F[prev]
     if any(corner in A for v,A in F.items() if v not in (0,last)):return
     extend(G,F,M,7,0,(0,last),tuple(a for a in F if a not in (0,last)),corner,K[j,7,0],fin)
     return
    corner,=(F[0]&F[last])-F[prev]
    assert corner==P[j]
    if any(corner in A for v,A in F.items() if v not in (0,last)):return
    nxt=len(F)
    for m in ((1,) if j==k-1 else (1,2,3)):
     def step(G,F,M,E):walk(G,F,M,nxt,last,j+1)
     extend(G,F,M,8,m,(0,last),tuple(a for a in F if a not in (0,last)),corner,K[j,8,m],step)
   walk(G,F,M,1,2,1)
 print('N3 fragmented',k,list(K.items()),S,flush=True)
 assert not S
