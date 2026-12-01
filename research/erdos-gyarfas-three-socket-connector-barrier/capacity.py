from itertools import combinations
from functools import cache
from arcs import port
W=(port[0,1],port[1,2],port[0,2])
D={4,8,16,32,64,128}
def allow(k,S,D):
 return all(t-k-2<1 or any(t-k+w in D for w in S) for t in D)
@cache
def amax(a,S,D):
 if a<=2:return min(1,a-1)
 return 2 if allow(a+1,S,D) else 1
def formula(Q,D):
 n=sum(Q);floor=0
 for i,a in enumerate(Q):
  slack=max(0,2*a-n+1)
  M=amax(a,frozenset(W[i]),frozenset(D))
  if M:floor=max(floor,(slack+M-1)//M)
 v=n+floor;return v+1-v%2
def test(T,cap):
 D={1<<i for i in range(2,T.bit_length())}
 A=[{k for k in range(1,cap) if allow(k,s,D)} for s in W]
 best=None;Y=[]
 for n in range(3,cap+1):
  if best is not None and n>best:break
  for a,x in combinations(range(1,n),2):
   Q=(a,x-a,n-x)
   if Q[:2]==(1,1):continue
   if n in D or any(t not in S or n-t not in S for t,S in zip(Q,A)):continue
   b=formula(Q,D)
   if best is None or b<best:best=b;Y.clear()
   if b==best:Y.append((n,Q,tuple(amax(a,frozenset(W[i]),frozenset(D)) for i,a in enumerate(Q))))
 assert best is not None and best<=cap
 return best,Y
for T,c in ((32,50),(64,80),(128,140)):
 x=test(T,c);print(T,x,flush=True)
from itertools import product
C=[(a,b,c) for a,b,c in product(*(sorted(x) for x in W)) if
   all(a+b+c-u in X for u,X in zip((a,b,c),W))]
assert C==[(1,1,4),(1,1,10),(1,1,15)]
assert all(all(x+1 not in X for x in X) and min(X)>=1 and max(X)<=16 for X in W)
print('exact short-spectrum arc triples',C,'all three exterior spectra have no consecutive entries')
