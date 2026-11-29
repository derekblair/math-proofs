from itertools import combinations,product
from math import comb,factorial
from functools import lru_cache
from collections import Counter
from fractions import Fraction
def parts(m):
 for x,y,z in combinations(range(1,m),3):
  yield (x,y-x,z-y,m-z)
@lru_cache(None)
def forest_containing(m,t):
 # Each contracted block is distinguishable; t blocks are nontrivially oriented.
 # A singleton output path has no orientation to quotient out.
 s=Fraction(0)
 for q in parts(m):
  k=sum(z==1 for z in q)
  for i in range(max(0,t-(m-k)),min(t,k)+1):
   assign=comb(k,i)*comb(m-k,t-i)*factorial(t)*factorial(m-t)
   s+=Fraction(assign*2**t,2**(4-k+i))
 ans=s/factorial(4)
 assert ans.denominator==1
 return ans.numerator
def identity(n):
 ans=0
 for mask in range(1<<n):
  s=mask.bit_count()
  if s>n-4:continue
  t=(mask&~((mask<<1)|(mask>>(n-1)))).bit_count()
  ans+=(-1)**s*forest_containing(n-s,t)
 return ans
def edge(x,y):return (x,y) if x<y else (y,x)
def valid(S,n):
 d=[0]*n;p=list(range(n))
 def root(x):
  while p[x]!=x:x=p[x]
  return x
 for x,y in S:
  d[x]+=1;d[y]+=1;a,b=root(x),root(y)
  if d[x]>2 or d[y]>2 or a==b:return False
  p[a]=b
 return True
def fix(n,sgn,k):
 chord={(x,y) for x,y in combinations(range(n),2) if y-x not in (1,n-1)}
 orbits=[]
 while chord:
  e=next(iter(chord));o=set();a=e
  while a not in o:
   o.add(a);a=edge((sgn*a[0]+k)%n,(sgn*a[1]+k)%n)
  assert a==e and o<=chord
  chord-=o
  if len(o)<=n-4 and valid(o,n):orbits.append(tuple(o))
 orbits.sort(key=len)
 count=0
 def scan(i,S):
  nonlocal count
  if len(S)==n-4:count+=1;return
  for j in range(i,len(orbits)):
   if len(S)+len(orbits[j])>n-4:break
   Q=S+orbits[j]
   if valid(Q,n):scan(j+1,Q)
 scan(0,())
 return count
for n in range(9,13):
 I=identity(n)
 traces=[I]
 # Reflections conjugate within parity, rotations grouped by order.
 D={}
 for s,k in product((-1,1),range(n)):
  if (s,k)==(1,0):continue
  from math import gcd
  typ=(s,k%gcd(2,n) if s<0 else gcd(k,n))
  if typ not in D:D[typ]=fix(n,s,k)
  traces.append(D[typ])
 assert sum(traces)%(2*n)==0
 print(n,'identity',I,'class traces',D,'orbits',sum(traces)//(2*n),flush=True)
