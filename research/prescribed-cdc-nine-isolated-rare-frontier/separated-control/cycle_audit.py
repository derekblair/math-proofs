from itertools import product
from functools import lru_cache
@lru_cache(None)
def half(M):
 if M.bit_count()==1:return ((),)
 least=M&-M
 R=[]
 A=(M-1)&M
 while A:
  if A&least:
   B=M^A
   for a in half(A):
    for b in half(B):
     R.append(tuple(sorted((*a,*b,M))))
  A=(A-1)&M
 return tuple(R)
def color_bad(X):
 # Try all three possible initial colors. Flow equations along the circuit
 # uniquely fix the remaining colors, checking each actual edge as we go.
 for c0 in (1,2,3):
  c=c0
  for x in X:
   if c==x:break
   c^=x
  else:
   if c==c0:return False
 return True
def rows(k):
 N=1<<k
 ones=(1<<k)-1
 T=[tuple(x for x in T if x.bit_count()<k-1) for T in half(ones^1)]
 D=[]
 for X in product((1,2,3),repeat=k-1):
  q=0
  for x in X:q^=x
  if q!=1:continue
  X=(1,*X)
  if not color_bad(X):continue
  Q=[0]*N
  for M in range(1,N):
   h=M&-M
   Q[M]=Q[M^h]^X[h.bit_length()-1]
  D.append(Q)
 return len(T),len(D),sum(all(any(Q[m]==0 for m in t) for Q in D) for t in T)
if __name__=='__main__':
 for k in range(3,9):print(k,rows(k))
