from cat import *
from math import factorial,comb
from functools import cache
from itertools import combinations
FAC=tuple(map(factorial,range(18)))
@cache
def mono(a,b):
 v=(1,)
 for x,y in zip(a,b):
  w=[0]*(len(v)+x+y+1)
  for i,z in enumerate(v):
   if z:
    for j in range(y+1):
     w[i+x+j+1]+=z*(-1)**j*comb(y,j)*FAC[i+x+j]//FAC[i]
  v=tuple(w)
 return sum(x*(FAC[17]//FAC[i]) for i,x in enumerate(v))
def counts(T,I,upper):
 W=[0]*5
 for l in bits(T):
  z=(min if upper else max)(I[i] for i in bits(l))
  W[z]+=1
 return tuple(W)
ordpos=[tuple(o.index(i) for i in range(5)) for o in p]
D={t:[(counts(t,I,0),counts(t,I,1)) for I in ordpos] for t in T if t.bit_count()>=4}
@cache
def factors(V):
 a=[0]*5;b=[0]*5;other=[]
 for l,u in V:
  if l>=u:return 0
  if l<0 and u==5:continue
  if l<0:a[u]+=1
  elif u==5:b[l]+=1
  else:a[u]+=1;other.append((l,u))
 def go(i):
  if i==len(other):return mono(tuple(a),tuple(b))
  l,u=other[i];g=go(i+1);a[u]-=1;a[l]+=1;g-=go(i+1);a[l]-=1;a[u]+=1;return g
 return go(0)
def interval(s,sig,I):
 return (max(I[i] for i in bits(sig)),5) if s==0 else (-1,min(I[i] for i in bits(sig)))
def area(P,V,W):
 l,u=V;c,d=W
 return sum(sign*factors(tuple(sorted(P+[(a,b)]*2))) for a,b,sign in [(l,d,1),(l,c,-1),(u,d,-1),(u,c,1)] if a<b)
def outside(t,s,Z):
 X=[(0,i) for i in bits(t)]+[(1,i) for i in bits(s)]
 IX=[[interval(a,b,I) for a,b in X] for I in ordpos]
 for j in range(len(X)):
  for q in range(5):
   w=0
   for I,J in zip(ordpos,IX):
    l,u=J[j];l=max(l,I[q])
    if l<u:w+=factors(tuple(sorted(J[:j]+[(l,u)]+J[j+1:])))
   if Z<=3*w<=2*Z:return 1
 for j,k in combinations(range(len(X)),2):
  w=sum(area([J[i] for i in range(len(X)) if i not in (j,k)],J[j],J[k]) for J in IX)
  if 2*Z<=3*w<=4*Z:return 2
 return 0
def main():
 reps=[t for t in T if t.bit_count()>=4 and t==min(mapped(t,z) for z in maps)]
 C=Counter()
 for t in reps:
  for s in D:
   if t.bit_count()+s.bit_count()<10:continue
   W=[mono(b,a) for (a,_),(_,b) in zip(D[t],D[s])]
   Z=sum(W)
   assert Z>0
   if any(Z<=3*sum(w for I,w in zip(ordpos,W) if I[i]<I[j])<=2*Z for i,j in combinations(range(5),2)):
    C[0]+=1;continue
   z=outside(t,s,Z)
   if not z:raise RuntimeError(t,s)
   C[z]+=1
 print(dict(C),sum(C.values()),mono.cache_info(),factors.cache_info())
if __name__=="__main__":main()
