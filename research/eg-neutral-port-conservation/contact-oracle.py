"""Check color projection independently; test all pairs of short-face states."""
from itertools import product,combinations_with_replacement
from neutral import contact,EDGES,COLOUR,reflected_mask,bit,TARGET

def faces(D):
 for d in range(3,D+1):
  for u in range(d+1):
   for m in range(d-u+1):
    s=d-u-m
    if d==3 and not s:continue
    for k in range(s+1):
     if not any(d+m+2*s+k<=p<=d+2*m+6*s for p in TARGET):yield d,u,m,s,k

def old(A,B):
 old=set()
 d,u,m,s,k=A;e,v,n,t,l=B
 for U in range(3):
  for M in range(3-U):
   S=2-U-M
   if U>min(u,v) or M>min(m,n) or S>min(s,t):continue
   for a,b in product(range(S+1),repeat=2):
    if a+b>S or not(a<=k<=a+s-S and b<=l<=b+t-S):continue
    z=d+e-2; V=m+n-M; W=s+t-S; K=k+l+S-2*(a+b)
    if not any(z+V+2*W+K<=x<=z+2*V+6*W for x in TARGET):
     old.add(tuple(sorted([0]*U+[1]*M+[2]*S)))
 return old

cases=0
for A,B in combinations_with_replacement(tuple(faces(8)),2):
 c=contact(A,B)
 q={tuple(COLOUR[t] for t in e) for e in EDGES if c&bit(e)}
 assert q==old(A,B),(A,B,q,old(A,B))
 assert reflected_mask(c)==contact(B,A),(A,B,c)
 cases+=1
print('verified',cases,'palette pairs: all decorated contact sets reflect correctly and project to prior color supports')
