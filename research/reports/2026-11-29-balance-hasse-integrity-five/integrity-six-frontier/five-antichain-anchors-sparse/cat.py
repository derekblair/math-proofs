from itertools import permutations
from collections import Counter
N=5
S=range(1,32)
adj=[sum(1<<j for j in S if j>i and max((i&~j).bit_count(),(j&~i).bit_count())>1) for i in range(32)]
def scan(left,mask):
 yield mask
 while left:
  x=left&-left;left^=x
  yield from scan(left&adj[x.bit_length()-1],mask|x)
T=tuple(scan((1<<32)-2,0))
assert Counter(t.bit_count() for t in T)==Counter({i:k for i,k in enumerate([1,31,310,1200,1710,690,60])})
p=tuple(permutations(range(5)))
def bits(t):
 while t:
  j=t&-t;t^=j;yield j.bit_length()-1
maps=[tuple(sum(1<<o[i] for i in bits(x)) for x in range(32)) for o in p]
def mapped(t,z):return sum(1<<z[j] for j in bits(t))
if __name__=='__main__':
 reps=[t for t in T if t.bit_count()>=4 and t==min(mapped(t,z) for z in maps)]
 print(Counter(t.bit_count() for t in reps))
 print(sum(sum(s.bit_count()+t.bit_count()>=10 for s in T) for t in reps))
