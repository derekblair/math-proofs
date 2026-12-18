from functools import cache
@cache
def singular_label(k):
    out=0
    def rank(rows):
        sp={}
        for a in rows:
            while a:
                i=a.bit_length()-1
                if i in sp:a^=sp[i]
                else:sp[i]=a;break
        return len(sp)
    for seq in range(1<<(2*k)):
        rows=[sum(((seq>>(i+j-1))&1)<<i for i in range(k+1)) for j in range(1,k+1)]
        r=rank(rows)
        odd=[a|(((seq>>(2*j))&1)<<(k+1)) for j,a in enumerate(rows)]
        even=[a|(((seq>>(2*j+1))&1)<<(k+1)) for j,a in enumerate(rows)]
        if rank(odd)==r and rank(even)==r:out+=2**(2*(k+1-r))
    return out

def literal(k,alpha,gamma,h):
 r=0
 for j in range(1,k+1):
  v=h>>(2*j-2)&1;w=h>>(2*j-1)&1
  for i in range(k+1):
   t=h>>(i+j-1)&1
   v^=(alpha>>i&1)*t
   w^=(gamma>>i&1)*t
  r|=v<<(2*j-2);r|=w<<(2*j-1)
 return r
for k in range(1,4):
 n=0
 for alpha in range(1<<(k+1)):
  for gam in range(1<<(k+1)):
   changes={literal(k,alpha,gam,h) for h in range(1<<(2*k))}
   n+=(1<<(2*k))//len(changes)
 assert n==singular_label(k)
 print("LITERAL-HANKEL",k,n)
for k in range(4,8):
 print("HANKEL",k,singular_label(k))
def rank(rows):
 b={}
 for x in rows:
  while x:
   i=x.bit_length()-1
   if i in b:x^=b[i]
   else:b[i]=x;break
 return len(b)
def reg(poly,d,e):
 n=poly.bit_length()-1;assert n==d*e
 def mul(x,y):
  z=0
  while y:
   if y&1:z^=x
   y>>=1;x<<=1
   if x>>n:x^=poly
  return z
 def lam(x):return x>>(n-1)&1
 T=2
 D=0
 for a in range(1<<n):
  rows=[sum(lam(mul(mul(a,1<<j),1<<i))<<j for j in range(n)) for i in range(n)]
  rhs0=[lam(mul(a,mul(1<<i,1<<i))) for i in range(n)]
  rhs1=[lam(mul(T,mul(a,mul(1<<i,1<<i)))) for i in range(n)]
  r=rank(rows)
  if rank([x|(b<<n) for x,b in zip(rows,rhs0)])==r and rank([x|(b<<n) for x,b in zip(rows,rhs1)])==r:
   D+=1<<(2*(n-r))
 actual=D<<n
 q=1<<d;bound=q**e*(q**(2*e)+q**(e-1)*(q**e-1))
 assert actual<=bound
 print("REGULAR-SHEAR",poly,d,e,actual,bound)
for p,d,e in ((4,1,2),(5,1,2),(8,1,3),(15,1,3),(21,2,2)):
 reg(p,d,e)
