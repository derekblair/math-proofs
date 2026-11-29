"""Exact fragmented five-pole boundary relations; 2+2+1, 2+1+1+1 and all singles."""
import twomark_types as A
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
X=[[A.xor(a,b)for b in range(16)]for a in range(16)]
P=[]
for i,j in combinations(range(5),2):
 c=[0]*5;c[i]=1;c[j]=2;P.append(c)
B=[((b[0],A.shift(b[0],2),A.shift(b[0],3)),(b[2],b[1],1))for b in A.B]
M=[(m[0],(m[1][1],m[1][4],m[1][0]))for m in A.W]
def assemble(poles,shapes):
 if min(map(sum,zip(*(q[1]for q in poles))))<4:return None
 n=0
 for s,W in enumerate(P):
  b=1;i=0
  for (r,_),d in zip(poles,shapes):
   p=W[i] if d==1 else 3*W[i]+W[i+1];i+=d
   b=X[b][r[p]]
  n+=(b&1)<<s
 return n
for m,b in ((2,1),(1,3),(0,5)):
 C=Counter()
 for x,y in product(combinations_with_replacement(M,m),combinations_with_replacement(B,b)):
  r=assemble(x+y,[2]*m+[1]*b)
  if r is not None:C[r.bit_count()]+=1
 print([2]*m+[1]*b,sorted(C.items()),flush=True)
