from geom import cycles,target
from glue_large import graph_bits,hit_graph
from random import Random
r=Random(1847);checked=0
def compare(G,M,L):
 global checked
 expected=any(target(d,(V&M).bit_count()) for V,d in L)
 assert bool(hit_graph(G,graph_bits(G),M))==expected
 checked+=1
for n in (63,64,65,79,127):
 for d in (3,4,5,6,7,8,9,15,16,17,23,24,28,30,31,32,33):
  for s in (0,n-d,max(0,64-d//2)):
   Q=list(range(s,min(n,s+d)))
   if len(Q)!=d:continue
   G=[set() for _ in range(n)]
   for a,b in zip(Q,Q[1:]+Q[:1]):G[a].add(b);G[b].add(a)
   L=cycles(G)
   for m in range(d+1):compare(G,sum(1<<v for v in Q[:m]),L)
for t in range(150):
 n=r.randint(64,112); G=[set() for _ in range(n)]
 def add(a,b):G[a].add(b);G[b].add(a)
 for i in range(n):add(i,(i+1)%n)
 for _ in range(12):
  a,b=r.sample(range(n),2)
  if len(G[a])<3 and len(G[b])<3:add(a,b)
 L=cycles(G)
 for _ in range(9):compare(G,sum(1<<i for i in range(n) if r.random()<0.18),L)
print('Exact wide predicate / independent Python:',checked)
