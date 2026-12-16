from collections import Counter
from itertools import permutations
from pathlib import Path
from hashlib import sha256
import sys
from functools import cache

def bits(x):
 while x:
  u=x&-x;x^=u;yield u.bit_length()-1
def ren(x,p):
 return sum(((x>>i)&1)<<p[i]for i in range(4))
def pal(x,p):
 return sum(((x>>(2*i))&3)<<(2*p[i])for i in range(4))
def whole(x):
 return x|((1^(x&3)^((x>>2)&3)^((x>>4)&3))<<6)
def pure(F,S):
 for i in range(4):
  for j in range(i+1,4):
   if not (1<<i)&S or not (1<<j)&S:continue
   a=(1<<(2*i))|(1<<(2*j));b=a<<1
   if all(x^a in F and x^b in F for x in F):return True
 return False
P=list(permutations(range(4)))
mid=set();cap=set()
data=Path(sys.argv[1]).read_bytes()
assert sha256(data).hexdigest()=='92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7'
for row in data.decode().splitlines():
 a,c=row.split();C=tuple(int(x)for x in c);S=sum(1<<j for j in range(4)if C[1<<j]);xs=list(map(whole,bits(int(a,16))))
 if S.bit_count()>3:continue
 for p in P:
  X=ren(S,p)
  if not (X==7 or (X and not X&~6)):continue
  F=frozenset(pal(x,p)for x in xs)
  D=[0]*16
  for i,n in enumerate(C):D[ren(i,p)]=n
  if X==7:mid.add((F,tuple(D)))
  else:cap.add((F,tuple(D)))

def ceiling(c,b,s):
 if s==0:return min(c[b],2+c[b|1])
 return min(c[15^(b|1)],2+c[15^b])
assert len(mid)==372 and len(cap)==12
n=0
for F,C in mid:
 if pure(F,7) or C[1]<2 or any(w&3==1 for w in F):continue
 n+=1
 A=frozenset(x for x in F if not (x&3))
 assert any(G==A and all(D[b if s==0 else 15^b]>=ceiling(C,b,s)for b in (0,2,4,6)for s in (0,1))for G,D in cap)
assert n==3
print('middle exact 372 cap exact 12 eligible 3 cap-covered 3')
