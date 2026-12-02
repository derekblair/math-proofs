from geom import *
from glue_native import extend
from diamond_regions import rows
from math import comb
big=[(7,4),(8,3),(9,2),(9,3)]
def good(A,B,t):
 d,i=A; e,j=B
 return not target(d+e-2,i+j-t)
from pathlib import Path
counts=Counter();K1=Counter();K2=Counter(); Cases=Counter(); Kmore=Counter(); Kother=Counter(); Finals=Counter()
for D,R in rows():
 if not {(1,2),(1,3)}<=set(D):continue
 E={(0,1),(0,2),(0,3)}|set(D)
 fixed={i for i,w in enumerate(R) if set(w) in ({0,1,2},{0,1,3}) and len(w)==3}
 if len(fixed)!=2:continue
 other=[i for i,w in enumerate(R) if i not in fixed and len(w)==3]
 for S in product([0,1],repeat=len(other)):
  fill=fixed|{i for i,b in zip(other,S) if b}
  labels0=[(8,1),(8,2),(9,0),(9,1)]
  for N,U,V,L in product([(9,1)],labels0,labels0,[(5,0),(6,0)]):
   if U>V or (L==(6,0) and (8,2) in (U,V)):continue
   T=(N,L,U,V)
   ds=[t[0] for t in T]
   seats=[[ (i,j) for i,w in enumerate(R) if i not in fill for j,v in enumerate(w) if v==a] for a in range(4)]
   for P in product(*[list(compositions(ds[a]-sum(a in eg for eg in E),len(seats[a]))) for a in range(4)]):
    L={k:l for A,X in zip(seats,P) for k,l in zip(A,X)}
    G,F,C=patch(R,L,fill,ds)
    counts[T[0],len(E),'patch']+=1
    forced=set()
    A=sorted(set(range(len(G)))-forced,key=lambda v:(-sum(v in F[z] for z in range(4)),v))
    need=[m-len(forced&F[z]) for z,(d,m) in enumerate(T)]
    mask=lambda xs:sum(1<<x for x in xs)
    bitset={ab:mask(F[ab[0]]&F[ab[1]]) for ab in E}
    CYC=cycles(G)
    fs=[tuple(z for z in range(4) if v in F[z]) for v in A]
    left=[sum(z in f for f in fs) for z in range(4)]
    def go(i,ms):
     if i==len(A):
      if any(not good(T[a],T[b],(ms&bitset[a,b]).bit_count()) for a,b in E):return
      counts[T[0],len(E),'mask']+=1
      if not any(target(d,(b&ms).bit_count()) for b,d in CYC):
       j,=(F[0]&F[2])-F[1]
       if j in F[3]:return
       labels=[(5,0),(6,0),(7,3),(7,4),*((8,m) for m in (1,2,3)),*((9,m) for m in range(4))]
       def step(G,F,M,E):
        Cases[Qq]+=1
        k,=(F[0]&F[3])-F[1]
        if any(k in F[i] for i in (2,4)):return
        for Y in labels:
         if [T[1],Qq,Y].count((5,0))>1:continue
         def done(G,F,M,E):Finals[T,Qq,Y]+=1
         extend(G,F,M,*Y,(0,3),(1,2,4),k,Kother,done)
       for Qq in labels:
        if Qq==T[1]==(5,0):continue
        extend(G,F,ms,*Qq,(0,2),(1,3),j,Kmore,step)
       counts[T[0],len(E),'survive']+=1
       counts[T,len(E),'survivor_types']+=1
       counts[T,tuple((ab,(ms&bm).bit_count()) for ab,bm in sorted(bitset.items())),'signature']+=1
       if False:
        print('SURVIVE',T,R,sorted(fill),list(L.items()),ms,flush=True)
      return
     fx=fs[i]
     for z in fx:left[z]-=1
     if all(need[z]<=left[z] for z in fx):go(i+1,ms)
     if all(need[z]>0 for z in fx):
      for z in fx:need[z]-=1
      if all(need[z]<=left[z] for z in fx):go(i+1,ms|1<<A[i])
      for z in fx:need[z]+=1
     for z in fx:left[z]+=1
    if min(need)>=0:go(0,mask(forced))
print(sorted((repr(k),v) for k,v in counts.items()))

print(K1,K2,Cases)

print(Kmore,Cases)

print(Kother,Finals,flush=True)
assert Kmore['extension','tested']==2161993 and Kmore['extension','survive']==1291
assert Kother['extension','tested']==3187246 and Kother['extension','survive']==153
assert sum(Finals.values())==153
assert all(T[1]==(6,0) and a in ((5,0),(6,0)) and b in ((5,0),(6,0))
           for T,a,b in Finals)
