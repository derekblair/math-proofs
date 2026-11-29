from parity import parity,bridgeless
# Petersen vertices 0..4 on the outer pentagon and 5..9 in the inner star.
P={tuple(sorted(e))for i in range(5)for e in ((i,(i+1)%5),(i,5+i),(5+i,5+(i+2)%5))}
# Remove this independent triple; replace each of its ports by a separate leaf.
X=(0,2,8)
I=[v for v in range(10)if v not in X]; T=[];S=[]
for x in X:
 B=[]
 for u,v in sorted(P):
  if x in (u,v):
   a=(v if x==u else u); l=7+sum(map(len,S))+len(B)
   T.append((I.index(a),l));B.append(l)
 S.append(B)
T.extend((I.index(u),I.index(v)) for u,v in sorted(P)if u in I and v in I)
N=16
def add_cherry(v,extra):
 global N,T
 a=next(u if w==v else w for u,w in T if v in (u,w))
 T=[e for e in T if v not in e]+[(a,N),(N,v),(N,extra)]
 N+=1
for B in S:
 extra=N
 N+=1
 add_cherry(B[-1],extra)
 B.append(extra)
# Four new leaves along the outgoing branch toward v; all cuts on this
# branch meet either the original marked block or the new marked block.
l=[]
for i in range(4):
 extra=N;N+=1
 add_cherry(S[0][0],extra)
 l.append(extra)
S.append(l)
order=sum(S,[])+[v for v in range(N)if all(v not in B for B in S)]
T=[(order.index(u),order.index(v))for u,v in T]
S=[[order.index(u)for u in B]for B in S]
assert N==30 and list(map(len,S))==[4]*4
assert bridgeless(T,S)and not parity(T,S)
print('30-vertex simple cubic four-square obstruction to contraction 4-flow')
print(T,S)
# Direct case split for Petersen itself: all proper 3-edge-colorings
# would have a perfect matching complement to even circuits.
from itertools import combinations
PM=[]
for M in combinations(sorted(P),5):
 if len(set(sum(M,())))<10:continue
 A=[[]for _ in range(10)]
 for u,v in P-set(M):A[u].append(v);A[v].append(u)
 assert all(len(a)==2 for a in A)
 used=set();sizes=[]
 for u in range(10):
  if u in used:continue
  Q=[u];used.add(u)
  for v in Q:
   for w in A[v]:
    if w not in used:Q.append(w);used.add(w)
  sizes.append(len(Q))
 assert sizes==[5,5]
 PM.append(M)
assert len(PM)==6
print('independent Petersen check: six perfect matchings, each complement two odd 5-circuits')

# A short certificate, not the expensive signed search that discovered it.
from signed import materialize
order=(0,11,10,1,5,8,9,2,3,6,7,4,12,13,14,15)
C=materialize(T,S,order,1020)
print('literal uncomplicated unrestricted positive cover:',C)
