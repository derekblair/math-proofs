from geom import *
from glue import extend
from itertools import product,combinations
K=Counter()
K1=Counter();K2=Counter();K3=Counter()
def make(r):
 G=[set() for _ in range(6)];F={i:set() for i in range(3)}; seq={}
 def add(a,b): G[a].add(b);G[b].add(a)
 for i in range(3):add(i,i+3)
 for i in range(3):
  for p,l in enumerate((r[i],7-r[i])):
   arc=[3*p+(i-1)%3,*range(len(G),len(G)+l-1),3*p+i]
   seq[i,p]=arc
   G.extend(set() for _ in range(l-1))
   F[i].update(arc)
   for a,b in zip(arc,arc[1:]):add(a,b)
 return G,F,seq
for r in product(range(1,7),repeat=3):
 G,F,A=make(r)
 C=cycles(G)
 for M0 in product(*[[-1]+sorted(F[i]-{3,4,5}) for i in range(3)]):
  marked=set(M0)-{-1}
  if any(marked&F[i]!={x}-{-1} for i,x in enumerate(M0)):continue
  if sum(x<0 for x in M0)>1:continue
  rim=[({i,A[i,0][-2]},{i,A[(i+1)%3,0][1]}) for i in range(3)]
  if any(not(marked&(a|b)) for a,b in rim):continue
  # H4 marking limits each flank edge to only one mark; automatic since N0/N1.
  M=sum(1<<u for u in marked);K['base']+=1
  if any(target(d,(b&M).bit_count()) for b,d in C):continue
  K['base_survive']+=1
  def go(G,F,M,_):
   j=1
   if j in F[3]:
    K['unified']+=1;return
   def go2(G,F,M,_):
    j=2
    if any(j in F[c] for c in (3,4)):
     K['unified']+=1;return
    extend(G,F,M,6,4,(2,0),(1,3,4),j,K3,None)
   extend(G,F,M,6,4,(1,2),(0,3),j,K2,go2)
  extend(G,F,M,6,4,(0,1),(2,),0,K1,go)
print(K,K1,K2,K3)
assert K['base']==1359 and K['base_survive']==77 and not K['unified']
assert K1['extension','tested']==82 and K1['extension','survive']==12
assert K2['extension','tested']==16 and not K2['extension','survive']
