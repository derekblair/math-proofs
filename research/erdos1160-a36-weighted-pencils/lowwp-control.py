from itertools import combinations_with_replacement,product
from collections import Counter
def gr(L):
 basis={}
 for x in L:
  while x:
   j=x.bit_length()-1
   if j in basis:x^=basis[j]
   else:basis[j]=x;break
 return len(basis)
def lowwp(s):
 D=Counter()
 for d,terms in [(0,()),(1,((0,0),)),(2,((0,1),)),(2,((0,0),(0,1),(1,1))),(3,((0,1),(2,2)))]:
  for ce1,ce2 in ((0,0),(1,0),(0,1),(1,1),(1,2)):
   k=gr([ce1,ce2]);f=d+k
   if f>s:continue
   qidx={a:i for i,a in enumerate(combinations_with_replacement(range(f+2),2))}
   cidx={a:i for i,a in enumerate(combinations_with_replacement(range(f+2),3))}
   u,v=1<<f,1<<(f+1)
   def prod2(a,b):
    z=0
    for i in range(f+2):
     for j in range(f+2):
      if (a>>i)&(b>>j)&1:z^=1<<qidx[tuple(sorted((i,j)))]
    return z
   def prod3(a,b):
    z=0
    for i in range(f+2):
     if a>>i&1:
      for (j,k),h in qidx.items():
       if b>>h&1:z^=1<<cidx[tuple(sorted((i,j,k)))]
    return z
   def sq(q):
    z=0
    for (i,j),h in qidx.items():
     if i!=j and q>>h&1:z^=(1<<cidx[i,i,j])^(1<<cidx[i,j,j])
    return z
   core=sum(1<<qidx[t] for t in terms)
   norm=prod2(u,u)^prod2(u,v)^prod2(v,v)
   for a,b,w,ep in product(range(1<<d),range(1<<d),range(4),range(2)):
    q=core^(ep*norm)
    if not q:continue
    c=a^(ce1<<d);e=b^(ce2<<d)
    r=prod2(c,u)^prod2(e,v)^((w&1)*prod2(u,u))^((w>>1)*prod2(v,v))
    if not r:continue
    r1=prod2(c,v)^prod2(e,u^v)^((w&1)*prod2(v,v))^((w>>1)*prod2(u^v,u^v))
    L=[prod3(1<<i,q) for i in range(f)]+[prod3(u,r1)^prod3(v,r),prod3(u,r^r1)^prod3(v,r1)]
    sy=f+2-gr(L)
    J=[prod3(1<<i,z) for i in range(f+2) for z in (q,r,r1)]
    loss=gr(J+[sq(q)])-gr(J)
    D[s-f,sy-loss]+=1
 return D
if __name__=="__main__":
 print(sorted(lowwp(15).items()))
