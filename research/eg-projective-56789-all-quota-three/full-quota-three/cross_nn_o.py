from geom import *
from glue import extend
from itertools import product,combinations
from subprocess import check_output
from ast import literal_eval
def rows(file):
 data=literal_eval(check_output(['python',file],text=True).splitlines()[-1])
 return {(k[0][0],k[0][1],*(m for e,m in k[1])) for K,v in data
         if (k:=literal_eval(K))[-1]=='signature'}
NN=rows('mixed_nonagon_flank.py');NO=rows('mixed_octagon_flank.py')
def make(r,mob):
 G=[set() for _ in range(6)];F={i:set() for i in range(3)}; arc={}
 def add(a,b):G[a].add(b);G[b].add(a)
 for i in range(3):add(i,i+3)
 for i in range(3):
  for p,l in enumerate((r[i],(7 if i<2 else 6)-r[i])):
   a=3*p+(i-1)%3
   if mob and i==2:a=(a+3)%6
   z=3*p+i
   A=[a,*range(len(G),len(G)+l-1),z]
   arc[i,a]=A[1];arc[i,z]=A[-2]
   G.extend(set() for j in range(l-1));F[i].update(A)
   for u,v in zip(A,A[1:]):add(u,v)
 return G,F,arc
expected=[(5477, 144, 112, 20, 20), (5364, 112, 105, 0, 0)]
for mob in (0,1):
 K=Counter();Ext=[Counter(),Counter()];S=Counter()
 for r in product(range(1,7),range(1,7),range(1,6)):
  G,F,A=make(r,mob); C=cycles(G)
  for X in product(*[[-1]+sorted(F[i]) for i in (0,1)],[a for m in (1,2) for a in combinations(F[2],m)]):
   marks=[{X[0]}-{-1},{X[1]}-{-1},set(X[2])]
   M=set.union(*marks)
   if any(M&F[i]!=marks[i] for i in range(3)):continue
   def sig(i,a,b):
    t=len(M&{i,i+3})
    return ((9,len(marks[a])),(9 if b==1 else 8,len(marks[b])),t,
     len(M&{i+3,A[a,i+3]}),len(M&{i,A[a,i]}),
     len(M&{i+3,A[b,i+3]}),len(M&{i,A[b,i]}))
   if sig(0,0,1) not in NN or sig(2,0,2) not in NO:continue
   marksM=sum(1<<u for u in M)
   K['band']+=1
   if any(target(d,(b&marksM).bit_count()) for b,d in C):continue
   K['survive']+=1
   seq=[(0,0,1),(2,0,2)]
   def step(G,F,M,z):
    if z==2:S['survive']+=1;return
    c,a,b=seq[z]
    # If a prior high face fills this corner it is not a new vertex.
    if any(c in F[i] for i in range(3,len(F))):
     step(G,F,M,z+1);return
    def cont(G,F,M,R):step(G,F,M,z+1)
    extend(G,F,M,6,4,(a,b),tuple(i for i in F if i not in (a,b)),c,Ext[z],cont)
   step(G,F,marksM,0)
 print(mob,K,Ext,S,flush=True)
 assert not S and not Ext[1]["extension","survive"]
 assert (K["band"],K["survive"],Ext[0]["extension","tested"],Ext[0]["extension","survive"],Ext[1]["extension","tested"])==expected[mob]
