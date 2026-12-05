from functools import cache
from math import comb
from collections import Counter,deque
from itertools import combinations
@cache
def kpair(n):
    I=[0]*(n//2+1)
    for d in range(1,n//2+1):
        I[d]=(2**d-sum(j*I[j] for j in range(1,d) if d%j==0))//d
    D=[1]+[0]*n
    for a in range(1,n+1):
        mul=1 if a%2 else 1+sum(I[d] for d in range(1,a//2+1) if (a//2)%d==0)
        old=D
        D=[sum(comb(mul+i-1,i)*old[k-i*a] for i in range(k//a+1)) for k in range(n+1)]
    return D[n]
@cache
def pencilr(n):
    I=[0]*(n//2+1)
    for d in range(1,n//2+1):
        I[d]=(2**d-sum(j*I[j] for j in range(1,d) if d%j==0))//d
    D=[{} for i in range(n+1)];D[0][0,0,0]=1
    def add(dim,r0,r1,r2,mul=1):
        old=[a.copy() for a in D]
        for j in range(dim,n+1):
            for k in range(1,j//dim+1):
                c=comb(mul+k-1,k)
                for (a,b,d),w in old[j-k*dim].items():
                    u=(a+k*r0,b+k*r1,d+k*r2)
                    D[j][u]=D[j].get(u,0)+c*w
    for j in range(1,n+1,2):add(j,j-1,j-1,j-1)
    for j in range(2,n+1,2):
        add(j,j-2,j,j);add(j,j,j-2,j);add(j,j,j,j-2)
        d=sum(I[k] for k in range(2,j//2+1) if j//2%k==0)
        if d:add(j,j,j,j,d)
    assert sum(D[n].values())==kpair(n)
    return D[n]

def ref(n):
 edges=list(combinations(range(n),2));M=len(edges)
 idx={e:i for i,e in enumerate(edges)}
 size=1<<M;mask=size-1
 def B(q,i,j):
  return 0 if i==j else (q>>idx[tuple(sorted((i,j)))])&1
 def rank(q):
  rows=[sum(B(q,i,j)<<j for j in range(n)) for i in range(n)]
  span={}
  for z in rows:
   while z:
    j=z.bit_length()-1
    if j in span:z^=span[j]
    else:span[j]=z;break
  return len(span)
 perms=[]
 for i in range(n):
  for j in range(n):
   if i==j:continue
   perms.append([sum((B(q,a,b)^(B(q,j,b) if a==i else 0)^(B(q,a,j) if b==i else 0))<<k for k,(a,b) in enumerate(edges)) for q in range(size)])
 seen=set();C=Counter()
 for x in range(size*size):
  if x in seen:continue
  a,b=x&mask,x>>M
  C[rank(a),rank(b),rank(a^b)]+=1
  Q=deque([x]);seen.add(x)
  while Q:
   t=Q.popleft();a,b=t&mask,t>>M
   for p in perms:
    y=p[a]|(p[b]<<M)
    if y not in seen:seen.add(y);Q.append(y)
 return dict(C)
for n in range(5):
 A=ref(n);B=pencilr(n)
 assert A==B,(n,A,B)
 print("PENCIL-RANK-ORBITS",n,sum(A.values()),len(A))
print("PENCIL-RANK-A36",[(s,sum(w for rr,w in pencilr(s).items() if min(rr)>4),sum(w for rr,w in pencilr(s).items() if min(rr)<=4 and max(rr)>=6),sum(w for rr,w in pencilr(s).items() if max(rr)<=4)) for s in (14,15,16)])
