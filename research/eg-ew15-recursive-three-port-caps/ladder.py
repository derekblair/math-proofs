from itertools import product, permutations
S=((1,1,1),(6,6,6),(120,124,124),(32736,32760,32760))
W=sorted({P for s in S for P in permutations(s)})
assert len(W)==8
def bounds(m):
 a=(m&-m).bit_length()-1;b=m.bit_length()-1
 assert m==((1<<(b+1))-(1<<a))
 return a,b
W=[tuple(map(bounds,s)) for s in W]
neighbors=((1,3,-1),(0,2,4),(1,5,-1),(0,4,-1),(1,3,5),(2,4,-1))
cycles=((0,1,4,3),(1,2,5,4),(0,1,2,5,4,3))
windows=tuple(tuple((v,next(j for j,w in enumerate(neighbors[v]) if w not in (C[i-1],C[(i+1)%len(C)]))) for i,v in enumerate(C)) for C in cycles)
counts=[0]*3; total=survive=0
for X in product(W,repeat=6):
 total+=1
 for j,R in enumerate(windows):
  a=b=len(R)
  for v,k in R:
   lo,hi=X[v][k];a+=lo;b+=hi
  if any(a<=t<=b for t in (4,8,16,32)):
   counts[j]+=1
   break
 else:
  survive+=1
assert total==262144 and not survive
print('assignments',total,'first target by cycle',counts,'surviving',survive)
