from itertools import combinations
n=5
ij=[(i,j) for i in range(n) for j in range(i,n)]
idx={p:k for k,p in enumerate(ij)}
def mul(a,b):
 c=0
 for i in range(n):
  for j in range(n):
   if (a>>i)&(b>>j)&1:c^=1<<idx[tuple(sorted((i,j)))]
 return c
def change(q,M):
 t=0
 for k,(i,j) in enumerate(ij):
  if (q>>k)&1:t^=mul(M[i],M[j])
 return t
x,y,z,u,v=(1<<i for i in range(n))
S=(x,y,z,v,u^v);T=(x,x^y,z,v,u)
C=[]
for q in range(1<<len(ij)):
 r=change(q,S)
 if change(r,S)!=(q^r) or change(q,T)!=r:continue
 C.append((q,r))
singular=sum(q!=0 and any((q,r)==(mul(l,u),mul(l,v)) for l in (x,z,x^z)) for q,r in C)
assert len(C)==16 and singular==3
print("SEMILINEAR-FIRST-W-SHORT1",len(C),singular,len(C)-singular-1)
