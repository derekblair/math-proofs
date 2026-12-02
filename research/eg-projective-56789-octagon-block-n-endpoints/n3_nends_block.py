from geom import *
from glue import extend
from collections import Counter,defaultdict
T=(9,9,7);R=[(0,1,2),(0,1,2)]
G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(T)},{0},T)
p0=C[0];p1,=(F[0]&F[1])-{p0}
P=[p0,p1]
while len(P)<9:
 x,=(G[P[-1]]&F[0])-set(P)
 P.append(x)
assert P[0] in G[P[-1]]
for k in range(4,9):
 K=defaultdict(Counter);S=Counter()
 for marks in combinations(range(1,k),3):
  M0=sum(1<<P[i] for i in marks)
  for m_end in (0,3):
   need=m_end-(1 in marks)
   if need<0:continue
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
     d=9 if j==k-1 else 8
     for m in ((0,3) if j==k-1 else (1,2,3)):
      def step(G,F,M,E):walk(G,F,M,nxt,last,j+1)
      extend(G,F,M,d,m,(0,last),tuple(a for a in F if a not in (0,last)),corner,K[j,d,m],step)
    walk(G,F,M,1,2,1)
 print('N3',k,list(K.items()),S,flush=True)
 assert not S and max(j for j,d,m in K)<k-1
