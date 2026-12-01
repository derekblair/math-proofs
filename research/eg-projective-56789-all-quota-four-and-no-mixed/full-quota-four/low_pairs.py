from geom import *
from glue import extend
from collections import Counter,defaultdict
from itertools import product,combinations
DS={'O':(8,2),'P':(5,0),'Q':(5,1),'H':(6,0)}
def norm(w):return min(a[i:]+a[:i] for a in (w,w[::-1]) for i in range(len(w)))
def orient(w): return min(a[i:]+a[:i] for a in (w,w[::-1]) for i in range(len(w)) if a[i] in 'PQ' and a[(i+1)%len(w)]=='O')
words=set()
for l in (1,2):
 for w0 in product('PQH',repeat=5):
  w='OO'+''.join(w0[:l])+'OO'+''.join(w0[l:])
  if any(a+b in ('PP','HQ','QH','OH','HO') for a,b in zip(w,w[1:]+w[0])):continue
  if w.count('P')==1 and ('PO' in w+w or 'OP' in w+w):continue
  words.add(norm(w))
def test(w):
 A=DS[w[0]]; T=(9,8,A[0]);R=[(0,1,2),(0,1,2)]
 G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(T)},{0},T)
 f=(F[1]&F[2])-F[0] if A[1] else set()
 K=defaultdict(Counter); S=0
 def walk(G,F,M,last,prev,i,types):
  nonlocal S
  if i==len(w):S+=1;return
  corner,=(F[0]&F[last])-F[prev]
  if any(corner in A for j,A in F.items() if j not in (0,last)):return
  t=w[i]
  def step(G,F,M,E):
   new=len(F)-1
   for j,o in enumerate(types):
    if t=='P' and o in 'QH' or o=='P' and t in 'QH':
     if len(F[j]&F[new])!=2:return
   walk(G,F,M,new,last,i+1,types+t)
  extend(G,F,M,*DS[t],(0,last),tuple(j for j in F if j not in (0,last)),corner,K[i],step)
 for A in combinations(F[1]-(F[0]|F[2]),2-len(f)):
  M=sum(1<<v for v in set(A)|f)
  if any(target(d,(b&M).bit_count()) for b,d in cycles(G)):continue
  walk(G,F,M,1,2,2,'-O'+w[0])
 return K,S
assert len(words)==21
print('words',len(words),flush=True)
for w in sorted(map(orient,words)):
 K,S=test(w)
 print(w,list(K.items()),S,flush=True)
 assert S==0
