from geom import *
from glue_native import extend
P=dict(P=(5,0),Q=(5,1),H=(6,0),U=(6,4),B=(7,0),C=(7,3),J=(8,1),O=(8,2),N=(9,0),M=(9,1),X=(10,0))
def pair(a,b,t):
 d,m=P[a];e,n=P[b];return t<=min(m,n) and 2-t<=min(d-m,e-n) and not target(d+e-2,m+n-t)
def ok(a,b):return any(pair(a,b,t) for t in range(3))
def base(a,b):
 if not(ok('X',a) and ok('X',b) and ok(a,b)):return
 T=(10,P[a][0],P[b][0]); R=[(0,1,2)]*2
 G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(T)},{0},T)
 A=F[1]-F[0];B=F[2]-F[0]
 CY=cycles(G)
 for H,L in product(combinations(A,P[a][1]),combinations(B,P[b][1])):
  H,L=set(H),set(L);m=H|L
  if m&F[1]!=H or m&F[2]!=L:continue
  if not pair(a,b,len(m&F[1]&F[2])):continue
  M=sum(1<<i for i in m)
  if not any(target(d,(x&M).bit_count()) for x,d in CY):yield G,F,M
S=Counter(); K=defaultdict(Counter)
for a,b in product(P,repeat=2):
 for G,F,M in base(a,b):
  c,=(F[0]&F[2])-F[1]
  for w in P:
   if not ok(b,w):continue
   extend(G,F,M,*P[w],(0,2),(1,),c,K[a+b+w],lambda G,F,M,E:S.update([a+b+w]))
S={w:n for w,n in S.items()}
assert all(w[::-1] in S for w in S)
print(len(S),sum(S.values()),sum(c['extension','tested'] for c in K.values()))
for p in P:
 print(p,' '.join(w[0]+w[2] for w in sorted(S) if w[1]==p),flush=True)
import json
json.dump(S,open('x0-rim-triples.json','w'),sort_keys=True)
assert len(S)==468 and sum(S.values())==8682
assert sum(c['extension','tested'] for c in K.values())==215138
assert not any(w[1]=='U' for w in S)
