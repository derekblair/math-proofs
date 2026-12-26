from itertools import product
from random import Random
def formula(U,A,B,C):
 t=A&B&C; o=(A^B^C)^t; w=((A&B)|(A&C)|(B&C))^t
 return 2*w.bit_count()+2*(o&U).bit_count()+(t&U).bit_count()

def query(U,A,B,depth=32):
 mask=(1<<depth)-1
 z=mask^U; diff=A^B; both=A&B; none=mask^(A|B)
 baseline=2*(diff&U).bit_count()+(both&U).bit_count()
 ideal=both
 weight2=(z&(A|B))|(U&none)
 weight1=U&both
 return baseline,ideal,weight1,weight2
for u,a,b,c in product(range(2),repeat=4):
 base,ideal,w1,w2=query(u,a,b,1)
 mismatch=ideal^c
 assert base+(w1&mismatch).bit_count()+2*(w2&mismatch).bit_count()==formula(u,a,b,c)
class Trie:
 def __init__(self,keys):
  self.keys=set(keys)
  self.root={}
  for key in self.keys:
   d=self.root
   for i in range(31,-1,-1):d=d.setdefault((key>>i)&1,{})
   d['out']=key
 def walk(self,ideal,w1,w2,r):
  def rec(v,y,left):
   if left<0:return
   if y<0:yield v['out'];return
   p=ideal>>y&1;c=(w1>>y&1)+2*(w2>>y&1)
   if p in v:yield from rec(v[p],y-1,left)
   if p^1 in v:yield from rec(v[p^1],y-1,left-c)
  return rec(self.root,31,r)
rng=Random(1755)
keys=[rng.getrandbits(32) for i in range(8000)]
ts=Trie(keys)
for k in range(120):
 U,A,B=[rng.getrandbits(32) for i in range(3)]
 budget=rng.randrange(9,29)
 base,ideal,w1,w2=query(U,A,B)
 assert set(ts.walk(ideal,w1,w2,budget-base))=={c for c in ts.keys if formula(U,A,B,c)<=budget}
print("All 16 pointwise identities and 120 queries against 8,000 keys passed")
