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
import sys,json
eligible=json.load(open('x0-rim-triples.json'))
labels=tuple(x for x in P if x!='U')
for L in sys.argv[1:]:
 K=defaultdict(Counter);S=Counter()
 for a,b in product(labels,repeat=2):
  if a>b or a+L+b not in eligible:continue
  for G,F,M in base(a,L):
   c,=(F[0]&F[2])-F[1]
   def step0(G,F,M,E):
    j,=(F[0]&F[3])-F[2]
    k,=(F[0]&F[1])-F[2]
    if j in F[1] or k in F[3]:return
    for Y in labels:
     if not ok(b,Y) or L+b+Y not in eligible or a==Y=='P' or L==Y=='P':continue
     def step1(G,F,M,E):
      if k in F[4]:return
      for Z in labels:
       if not ok(a,Z) or Z+a+L not in eligible or (a+L+b+Y).count('P')+(Z=='P')>1:continue
       extend(G,F,M,*P[Z],(0,1),(2,3,4),k,K[3],lambda G,F,M,E:S.update([Z+a+L+b+Y]))
     extend(G,F,M,*P[Y],(0,3),(1,2),j,K[2],step1)
   extend(G,F,M,*P[b],(0,2),(1,),c,K[1],step0)
 print(L,dict(K),sum(S.values()),len(S),flush=True)
 for w,s in sorted(S.items()):print(w,s,flush=True)
assert L=='P' and len(S)==82 and sum(S.values())==293
assert K[3]['extension','tested']==2412312
