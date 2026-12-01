from geom import *
from glue import extend
from collections import Counter,defaultdict
from itertools import product,combinations
D={'P':(5,0),'Q':(5,1),'H':(6,0),'B':(7,0),'C':(7,3),'D':(7,4),'O':(8,2),'T':(8,3),'1':(9,1),'2':(9,2),'3':(9,3)}
def ok(a,b):
 d,m=D[a];e,n=D[b]
 return any(not target(d+e-2,m+n-t) for t in range(min(2,m,n)+1) if 2-t<=min(d-m,e-n))
def check(w):
 l,a=w[:2]; ts=(9,D[a][0],D[l][0]); R=[(0,1,2),(0,1,2)]
 G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(ts)},{0},ts)
 f=(F[1]&F[2])-F[0] if l=='Q' else set()
 K=defaultdict(Counter);S=0
 def walk(G,F,M,last,prev,i,types):
  nonlocal S
  if i==len(w):S+=1;return
  p,=(F[0]&F[last])-F[prev]
  if any(p in R for j,R in F.items() if j not in (0,last)):return
  x=w[i]
  def step(G,F,M,E):
   j=len(F)-1
   for z,y in enumerate(types):
    if (x=='P' and y in 'QH') or (y=='P' and x in 'QH'):
     if len(F[j]&F[z])!=2:return
   walk(G,F,M,j,last,i+1,types+x)
  extend(G,F,M,*D[x],(0,last),tuple(j for j in F if j not in (0,last)),p,K[i],step)
 for A in combinations(F[1]-(F[0]|F[2]),D[a][1]-len(f)):
  M=sum(1<<v for v in set(A)|f)
  if any(target(d,(b&M).bit_count()) for b,d in cycles(G)):continue
  walk(G,F,M,1,2,2,'-'+a+l)
 return K,S
words=0
for run in product('BO','BCDOT123','BCDOT123','BO'):
 if run>run[::-1] or not all(ok(a,b) for a,b in zip(run,run[1:])):continue
 for l,r,nextlow in product('PQ','PQ','PQH'):
  w=l+''.join(run)+r+nextlow
  if (run[0]=='B' and l=='Q') or (run[-1]=='B' and r=='Q'):continue
  if not ok(l,run[0]) or not ok(r,run[-1]) or not ok(r,nextlow) or r+nextlow in ('HQ','QH'):continue
  words+=1
  K,S=check(w)
  print(w,list(K.items()),S,flush=True)
  assert S==0

assert words==262
print("word count",words)
