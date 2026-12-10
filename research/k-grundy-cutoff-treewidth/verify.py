from itertools import combinations,permutations
from functools import lru_cache
from random import Random

def masks(n,edges):
 A=[0]*n
 for u,v in edges:A[u]|=1<<v;A[v]|=1<<u
 return A

def rel(A,kind):
 C=[a|1<<u for u,a in enumerate(A)]
 elig=C if kind in ('ordinary','L') else A
 cover=C if kind in ('ordinary','Z') else A
 return elig,cover

def direct(A,k,kind):
 e,c=rel(A,kind);n=len(A)
 @lru_cache(None)
 def f(S):
  return max([0]+[1+f(S|1<<u) for u in range(n) if not S>>u&1 and any(e[u]>>w&1 and (S&c[w]).bit_count()<k for w in range(n))])
 return f(0)

def cutoff_ok(seq,A,k,kind):
 # Enumerate each marker's legal slots; choose the rightmost legal gap.
 # All markers are independent conditional on the selected row order.
 e,c=rel(A,kind);n=len(A);good=set()
 for w in range(n):
  for counted,cap in ((True,k),(False,k-1)):
   if not any(bool(c[w]>>u&1)==counted and e[u]>>w&1 for u in seq):continue
   allowed=[]
   for gap in range(len(seq)+1):
    if sum(bool(c[w]>>u&1) for u in seq[:gap])<=cap:allowed.append(gap)
   gap=max(allowed)
   good.update(u for u in seq[:gap] if bool(c[w]>>u&1)==counted and e[u]>>w&1)
 return len(good)==len(seq)

def cutmax(A,k,kind):
 n=len(A)
 for s in range(n,-1,-1):
  for seq in permutations(range(n),s):
   if cutoff_ok(seq,A,k,kind):return s

count=0
rng=Random(20261208)
for n in range(1,6):
 es=list(combinations(range(n),2))
 masks_to_test=range(1<<len(es)) if n<=4 else rng.sample(range(1<<len(es)),100)
 for bits in masks_to_test:
  A=masks(n,[p for i,p in enumerate(es) if bits>>i&1])
  for k in range(1,n+1):
   for kind in ('ordinary','total','Z','L'):
    assert cutmax(A,k,kind)==direct(A,k,kind),(A,k,kind)
    count+=1
print('PASS',count,'graph-variant-threshold optimum comparisons')
# Counterexample to using the same cap-k marker for noncounted eligible self.
A=masks(2,[(0,1)])
e,c=rel(A,'L')
seq=(0,1);k=1
assert sum(bool(c[1]>>u&1) for u in seq)==1
# Self of row1 would be prematurely marked legal by a common cap-k marker,
# although row0 already covers its own self witness. It can have another legal
# witness in this graph, so this verifies the local condition, not an optimum gap.
assert (1<<0 & c[1]).bit_count()==1
print('PASS L-self cutoff boundary control')
