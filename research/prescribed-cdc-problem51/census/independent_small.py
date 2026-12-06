"""Independent brute leaf-set / brute tree-flow check through n=20."""
from pathlib import Path
from itertools import combinations,product
from collections import Counter

def decode(s):
 n=ord(s[0])-63; A=[0]*n;q=0
 for v in range(1,n):
  for u in range(v):
   if (ord(s[1+q//6])-63)>>(5-q%6)&1:A[u]|=1<<v;A[v]|=1<<u
   q+=1
 return A
def bits(x):
 while x:
  b=x&-x;yield b.bit_length()-1;x^=b

def part(A,U):
 while U:
  V=U&-U;P=V
  while P:
   v=(P&-P).bit_length()-1;P&=P-1
   N=A[v]&U&~V;V|=N;P|=N
  yield V;U^=V

def valid(A,V,L):
 for I in combinations(range(len(A)),L):
  B=sum(1<<v for v in I);U=V^B
  if any((U&A[v]).bit_count()!=1 for v in I):continue
  if next(part(A,U))!=U:continue
  yield B

def has4(A,B):
 S=list(part(A,B));n=len(A)
 r=next(bits(B));q=[r];parent={r:-1}; p=[None]*n
 for v in q:
  for w in bits(A[v] if not(B>>v&1)else A[v]&~B):
   if B>>v&1 and B>>w&1:continue
   if w not in parent:parent[w]=v;q.append(w)
 assert len(q)==n
 L=[v for v in q if not B>>v&1]
 F={a:list(b for b in bits(A[a])if b!=parent[a])for a in L}
 def xor(z):
  c=0
  for x in z:c^=x
  return c
 for uses in product((0,1),repeat=len(L)):
  p[r]=p[q[1]]=1
  for a,t in zip(L,uses):
   x,y=(c for c in (1,2,3)if c!=p[a])
   v,w=F[a];p[v],p[w]=((x,y)if not t else (y,x))
  if all(xor(p[v]for v in bits(U))==0 for U in S):return True
 return False

for n in (10,18,20):
 L=n//2+1;V=(1<<n)-1;C=Counter()
 for line in Path(f'{n}.g6').read_text().splitlines():
  A=decode(line)
  for B in valid(A,V,L):
   C[len(list(part(A,B)))]+=1
   assert has4(A,B)
 print('independent combinations + flow brute',n,sorted(C.items()))
