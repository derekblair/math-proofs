from itertools import permutations, combinations
from functools import cache
P=[0,1,0,5,1,30,5,11,55,50,93,248,2999,2623,11487]
n=len(P);full=(1<<n)-1
@cache
def count(I):
 if I==full:return 1
 return sum(count(I|1<<j) for j in range(n) if not I>>j&1 and not P[j]&~I)
@cache
def win(I,x,y):
 if I>>x&1:return count(I)
 if I>>y&1:return 0
 return sum(win(I|1<<j,x,y) for j in range(n) if not I>>j&1 and not P[j]&~I)
N=count(0)
r=sorted(range(n),key=lambda x:-sum(2*win(0,x,y)>N for y in range(n) if x!=y))
assert all(2*win(0,x,y)>N for x,y in combinations(r,2))
for a,b,c in combinations(r,3):
 x,y,z=win(0,b,a),win(0,c,b),win(0,c,a)
 if z>max(x,y):
  assert min(x,y)>0
  prin=(a,b,c)
  six=[]
  def triple(I,r):
   if len(r)==3:return [count(I),0][r!=target]
   return sum(triple(I|1<<j,r+((j,) if j in prin else ())) for j in range(n) if not I>>j&1 and not P[j]&~I)
  for target in permutations(prin):
   triple=cache(triple.__wrapped__) if hasattr(triple,'__wrapped__') else cache(triple)
   six.append(triple(0,()))
  print(N,r,prin,x,y,z,six)
  break
