from geom import *
from glue_quick import extend
from itertools import product,combinations
from collections import Counter,defaultdict
D={'P':(5,0),'Q':(5,1),'H':(6,0),'B':(7,0),'C':(7,3),'D':(7,4),'J':(8,1),'O':(8,2),'T':(8,3),'0':(9,0),'1':(9,1),'2':(9,2),'3':(9,3)}
def ok(a,b):
 d,m=D[a]; e,n=D[b]
 return any(not target(d+e-2,m+n-t) for t in range(min(2,m,n)+1) if 2-t<=min(d-m,e-n))
L='PQH'; A='BCDJOT0123'
C0='0'
nexts=defaultdict(Counter); counts=defaultdict(Counter); finals=Counter()
for a,l,b in product('BO','PQ','BO'):
 if a>b or not(ok(C0,a) and ok(C0,l) and ok(C0,b) and ok(a,l) and ok(l,b)):continue
 ts=(9,D[a][0],D[l][0]); R=[(0,1,2),(0,1,2)]
 G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(ts)},{0},ts)
 V=range(len(G)); pool=F[0]|F[1]|F[2]
 for c in (None,):
  if int(c in F[2]) > D[l][1]:continue
  for la in combinations(F[2]-F[0],D[l][1]-int(c in F[2])):
   ml=set(la)
   remain=D[a][1]-len(ml&F[1])
   if remain<0:continue
   for aa in combinations(F[1]-(F[0]|F[2]),remain):
    M=sum(1<<v for v in ml|set(aa))
    if any(target(d,(m&M).bit_count()) for m,d in cycles(G)):continue
    j,=(F[0]&F[2])-F[1]
    def step(G,F,M,E):
     # On both sides, examine one additional actual rim seat; if it is smaller
     # it has a larger separator from the central singleton lower slot.
     assert 3 in F
     for x in 'BCDOT123':
      if not (ok(C0,x) and ok(b,x)):continue
      k,=(F[0]&F[3])-F[2]
      if k in F[1]:continue
      def after(G,F,M,E):
       for y in 'BCDOT123':
        if not (ok(C0,y) and ok(a,y)):continue
        h,=(F[0]&F[1])-F[2]
        if any(h in F[z] for z in (3,4)):continue
        def done(G,F,M,E):
         finals[y+a+l+b+x]+=1
        extend(G,F,M,*D[y],(0,1),(2,3,4),h,nexts[y+a],done)
      extend(G,F,M,*D[x],(0,3),(1,2),k,nexts[b+x],after)
    extend(G,F,M,*D[b],(0,2),(1,),j,counts[a+l+b],step)
 print(a+l+b,counts[a+l+b],sum(finals.values()),flush=True)
print('N0-FOCUS-FIN',len(finals),sum(finals.values()),sorted(finals.items()),flush=True)
