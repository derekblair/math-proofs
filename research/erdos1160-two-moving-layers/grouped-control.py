from itertools import combinations_with_replacement, product
def gf2rank(L):
 b={}
 for x in L:
  while x:
   i=x.bit_length()-1
   if i in b:x^=b[i]
   else:b[i]=x;break
 return len(b)
def addspan(S,a):
 return S|frozenset(x^a for x in S)
def subspaces(n):
 z={frozenset({0})}
 for i in range(1,1<<n):
  z|={addspan(s,i) for s in tuple(z)}
 return sorted(z,key=lambda s:(len(s),tuple(sorted(s))))
def quotient(K,n):
 B=[];S=frozenset({0})
 for x in range(1,1<<n):
  if x in K and x not in S:B.append(x);S=addspan(S,x)
 h=len(B)
 for x in range(1,1<<n):
  if x not in S:B.append(x);S=addspan(S,x)
 inv={}
 for a in range(1<<n):
  x=0
  for i,b in enumerate(B):
   if a>>i&1:x^=b
  inv[x]=a>>h
 return tuple(inv[1<<i] for i in range(n)),n-h
def poly(r):
 N=r+2;u,v=1<<r,1<<(r+1)
 ii={d:i for i,d in enumerate(combinations_with_replacement(range(N),2))}
 jj={d:i for i,d in enumerate(combinations_with_replacement(range(N),3))}
 def mul(x,y):
  w=0
  for i in range(N):
   for j in range(N):
    if (x>>i)&(y>>j)&1:w^=1<<ii[tuple(sorted((i,j)))]
  return w
 def times(u,q):
  z=0
  for i in range(N):
   if u>>i&1:
    for (a,b),k in ii.items():
     if q>>k&1:z^=1<<jj[tuple(sorted((a,b,i)))]
  return z
 def qpair(a,b,p):
  p0=u if p&1 else 0;p1=v if p&2 else 0
  q=mul(a,u)^mul(b,v)^mul(p0,p0)^mul(p1,p1)
  q1=mul(a,v)^mul(b,u^v)^mul(v,v)*(p&1)^mul(u^v,u^v)*(p>>1)
  return q,q1
 def invariants(q,q1):
  return [times(u,q1)^times(v,q),times(u,q^q1)^times(v,q1)]
 return qpair,invariants
D={}
for K in subspaces(4):
 (a,b,c,d),r=quotient(K,4)
 if gf2rank([a,b])!=2:continue
 qpair,inv=poly(r)
 for p,q in product(range(4),repeat=2):
  x,y=qpair(a,b,p);z,w=qpair(c,d,q)
  if gf2rank([x,y,z,w])<4:continue
  dim=4-gf2rank(inv(x,y)+inv(z,w))
  D[(r,dim)]=D.get((r,dim),0)+1
print("TWO-W-PATTERNS",sorted(D.items()))
assert max(k[1] for k in D)<=2
