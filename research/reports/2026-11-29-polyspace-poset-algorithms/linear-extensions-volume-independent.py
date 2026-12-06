from itertools import combinations,product
from functools import lru_cache
from math import lcm,factorial
from random import Random
from fractions import Fraction as Q

def count(P,A):
 n=len(P);P=tuple(P);A=list(A);Qv=[i for i in range(n) if i not in A];q=len(Qv)
 Pred=[sum(1<<j for j,y in enumerate(Qv) if P[x]>>y&1) for x in Qv]
 lo=[sum(1<<j for j,y in enumerate(Qv) if P[x]>>y&1) for x in A]
 hi=[sum(1<<j for j,y in enumerate(Qv) if P[y]>>x&1) for x in A]
 D=lcm(*range(1,n+1));val=0
 for C in product(*(range(2) if l else range(1) for l in lo)):
  def wt(S):
   v=S.bit_count()+sum((not (lo[i]&~S)) if z else bool(hi[i]&S) for i,z in enumerate(C))
   return D//v
  def rec(L,R):
   k=(R^L).bit_count()
   if not k:return 1
   if k==1:return wt(R)
   result=0
   for M in combinations([1<<i for i in range(q) if (R^L)>>i&1],k//2):
    S=L|sum(M)
    if all(not((S>>i)&1) or not(Pred[i]&~S) for i in range(q)):
     result+=rec(L,S)*rec(S,R)
   return result
  val+=(-1)**sum(C)*rec(0,(1<<q)-1)
 g,h=divmod(val*factorial(n),D**q);assert h==0;return g

def raw(P):
 @lru_cache(None)
 def f(S):
  return sum(f(S|(1<<i)) for i,p in enumerate(P) if not (S>>i&1) and not (p&~S)) if S!=(1<<len(P))-1 else 1
 return f(0)

def test():
 rnd=Random(407);N=0
 for n in range(1,10):
  E=[(i,j) for j in range(n) for i in range(j)]
  B=range(1<<len(E)) if n<5 else (rnd.randrange(1<<len(E)) for _ in range(100))
  for z in B:
   P=[0]*n
   for k,(i,j) in enumerate(E):
    if z>>k&1:P[j]|=(1<<i)|P[i]
   expected=raw(P)
   for size in [rnd.randrange(n+1),n]:
    A=[]
    for j in rnd.sample(range(n),n):
     if len(A)<size and all(not (P[y]>>j&1 or P[j]>>y&1) for y in A): A.append(j)
    assert count(P,A)==expected,(P,A,expected)
    N+=1
 print(N,'exact conditioned core/satellite comparisons')

if __name__=='__main__':
 test()
 # mu=5/32 cutoff, bases <= 2485/1000
 assert Q(2)**42 < Q(497,200)**32
 assert Q(5,2)**32*Q(24,25)**5 < Q(497,200)**32
 assert Q(2)**23 * Q(8,3)**5 < Q(1239,500)**23
 assert Q(5,2)**23 * Q(24,25)**5 < Q(1239,500)**23
