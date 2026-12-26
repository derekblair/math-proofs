from itertools import product
from random import Random

def coeff(q,i):
 return 1-2*((q&i).bit_count()%2)

def bits(v):
 return sum(1<<i for i,x in enumerate(v) if x%3)

def joined_zeros(U,L,R):
 Z=(1<<32)-1^U
 def pair(A,B):
  n=lambda m:m.bit_count()
  return (4*n(Z)-4*(n(Z&A)+n(Z&B))+6*n(Z&A&B)
            +2*(n(U&A)+n(U&B))-3*n(U&A&B))
 return sum(pair(l,r) for l,r in zip(L,R))

def unsigned_peak(t):
 a,b,c,d=t
 return max(abs(a+b)+abs(c+d),abs(a-b)+abs(c-d))

for t in product((-3,1,5),(-3,1,5),(-3,1,5),range(-6,7,2)):
 assert unsigned_peak(t)==max(abs(sum(x*coeff(q,i) for i,x in enumerate(t))) for q in range(4))
# Exact 3^5 local shape checks independently verify the bit-packing.
for u,a,b,c,d in product(range(3),repeat=5):
 got=joined_zeros(u!=0,(bits([a+b]),bits([a-b])),(bits([c+d]),bits([c-d])))
 got-=31*8 # padding frequencies have U=L=R=0
 ref=sum((u+s*sum(x*coeff(q,i) for i,x in enumerate((a,b,c,d))))%3==0
         for q,s in product(range(4),(-1,1)))
 assert got==ref
rng=Random(1726)
for _ in range(400):
 U=[rng.randrange(3) for _ in range(32)]
 A,B,C,D=([rng.randrange(3) for _ in range(32)] for i in range(4))
 L=[bits([a+s*b for a,b in zip(A,B)]) for s in (1,-1)]
 R=[bits([c+s*d for c,d in zip(C,D)]) for s in (1,-1)]
 assert joined_zeros(bits(U),L,R)==sum((u+s*sum(x*coeff(q,i) for i,x in enumerate(t)))%3==0
      for u,*t in zip(U,A,B,C,D) for q,s in product(range(4),(-1,1)))
print("189 unsigned tuples, 243 signed residue tuples and 400 packed differentials passed")
