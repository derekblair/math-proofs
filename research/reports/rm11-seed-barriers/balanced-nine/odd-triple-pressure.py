from itertools import product
from random import Random
def c(q,i):return 1-2*((q&i).bit_count()%2)
def exact(u,V):
 return min(sum((u+s*sum(a*c(q,i) for i,a in enumerate((*V,e))))%3==0 for q,s in product(range(4),(-1,1))) for e in range(3))
def pressure(U,A,B,C):
 threes=A&B&C
 twos=((A&B)|(A&C)|(B&C))^threes
 ones=(A^B^C)^threes
 return 2*twos.bit_count()+2*(ones&U).bit_count()+(threes&U).bit_count()
for u,*V in product(range(3),repeat=4):
 assert pressure(int(bool(u)),*map(bool,V))==exact(u,V)
def bits(v):
 return sum((1<<y) for y,x in enumerate(v) if x)
rng=Random(1726)
for i in range(300):
 U,A,B,C=[[rng.randrange(3) for _ in range(32)] for i in range(4)]
 assert pressure(*map(bits,(U,A,B,C)))==sum(exact(u,V) for u,*V in zip(U,A,B,C))
print("81 local cases and 300 packed controls passed")
