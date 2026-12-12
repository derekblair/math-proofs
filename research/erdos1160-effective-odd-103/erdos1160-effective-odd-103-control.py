from fractions import Fraction as F
from math import factorial, prod
from functools import lru_cache
rho,R,sig=F(84,53),F(485,306),F(23,10)
assert 3**53>2**84 and 3**306<2**485 and 5**10>2**23
assert 5**20>3**29 and 2**8>3**5 and 8**4>3**3
@lru_cache(4096)
def fac(n):
 r={};p=2
 while p*p<=n:
  while n%p==0:r[p]=r.get(p,0)+1;n//=p
  p+=1 if p==2 else 2
 if n>1:r[n]=1
 return r
def ord3(x):
 r=0
 while x%3==0:r+=1;x//=3
 return r
@lru_cache(4096)
def J(b):
 return sum(ord3(p**i-1) for p,e in fac(b).items() for i in range(1,e+1))
def log3ceil(x):
 a=0
 while 3**a<x:a+=1
 return a
@lru_cache(None)
def worst(a,b):
 fc=fac(b);s0=tuple(sorted((p for p,e in fc.items() for _ in range(e)),reverse=True));l0=len(s0);z=min(J(b),a)
 best=-1; sel=None
 for j in range(z+1):
  k=a-j;L=l0+j
  seq=factorial(L)//factorial(j)
  for e in fc.values():seq//=factorial(e)
  ed=log3ceil(seq)+log3ceil(a+1)+log3ceil(z+1)
  q=20*k; D=C=0
  for i,p in enumerate(s0+(3,)*j):
   D+=q;C+=q*(i+1)
   q+=log3ceil(p**20)
  for d in range(0 if k==0 else 1,k+1):
   B=20*(d*k*(k-d)//2+ed)+D*d+C
   if B>best:best=B;sel=(j,d)
 return F(best,20),sel
def higman(m):
 z=(-3,-2,-1)[m%3];d=(m-z)//3;k=m-d
 return (k*k*d+k*d)//2-d*d-k*k

def fl(x,base):
 r=0
 while base**(r+1)<=x:r+=1
 return r
def blound(a,b):
 jmax=min(a,fl(b,3)); ellmax=fl(b,5)
 T=log3ceil(b**40)
 best=0; data={}
 for ell in range(1,ellmax+1):
  for j in range(min(jmax,(T-5*ell-20)//40)+1):
   k=a-j;l=ell+j
   D=C=0
   for i in range(l):
    if i==0:q=40*k
    elif i<=ell:q=40*k+T-58*(ell-i) # 3^(29/20)<5
    else:q=40*(k+i-ell)+T
    D+=q; C+=(i+1)*q
   idx=(20*k*k+D)//(40*k) if k else 0
   ds={max(1,min(k,d)) for d in (idx,idx+1)} if k else {0}
   extra=log3ceil(factorial(l)//factorial(j))+log3ceil(jmax+1)+log3ceil(a+1)+log3ceil(ellmax+1)
   vv=max(40*(d*k*(k-d)//2+extra)+D*d+C for d in ds)
   best=max(best,vv); data[ell,j]=F(vv,40)*R
 return F(best,40),data

from math import isqrt
def primes_upto(top):
    sieve=bytearray(b'\x01')*(top+1)
    sieve[:2]=b'\x00\x00'
    for i in range(2,isqrt(top)+1):
        if sieve[i]:sieve[i*i::i]=b'\0'*((top-i*i)//i+1)
    return [i for i in range(5,top+1) if sieve[i]]
def cofactors(B,ell):
    P=primes_upto(B//5**(ell-1))
    def go(start,l,cap,prod):
        if l==0:
            yield prod
            return
        for i in range(start,len(P)):
            p=P[i]
            if p**l>cap: break
            yield from go(i,l-1,cap//p,prod*p)
    yield from go(0,ell,B,1)
def individual_bnv(a,b):
    ff={**fac(b),3:a}
    t=64
    def bits_hi(p):
        n=p**t
        return F((n-1).bit_length(),t)
    H=sum(bits_hi(p)*e**3 for p,e in ff.items())/8
    s=sum(bits_hi(p)*e for p,e in ff.items())
    return H+(8*max(ff.values())+F(1,3))*s+279*sum(ff.values())

from itertools import product
def F_model(a,b):
    ff=fac(b); ps=tuple(ff)
    js=min(a,J(b))
    extra_base=log3ceil(a+1)+log3ceil(js+1)
    extra_base+=log3ceil(prod(e+1 for e in ff.values()))
    best=0
    for ft in product(*(range(e+1) for e in ff.values())):
      if not max(ft):continue
      rf=max(ft)
      wp={p:log3ceil(p**40) for p in ff}
      U=sum(wp[p]*e for p,e in zip(ps,ft))
      Fcount=sum(wp[p]*(e**3//8+e) for p,e in zip(ps,ft))
      jf=sum(ord3(p**i-1) for p,e in zip(ps,ft) for i in range(1,e+1))
      odd=[p for p,e in zip(ps,ft) for _ in range(ff[p]-e)]
      for j in range(min(jf,a)+1):
          k=a-j; L=len(odd)+j
          c=40*k+U;D=C=0
          S=tuple(sorted(odd,reverse=True))+(3,)*j
          for i,p in enumerate(S):
              D+=c;C+=c*(rf+i+1)
              c+=wp.get(p,40)
          extra=extra_base+log3ceil(factorial(L)//factorial(j))
          for d in range(1,k+1) if k else [0]:
              actions=min(40*rf*d*d,40*d*d+d*(U+40))
              val=20*d*k*(k-d)+D*d+C+Fcount+40*extra+actions
              best=max(best,val)
    return F(best,40)
for m in range(103,148):
 L=higman(m);bad=[]; num=0; count=0; blocks=0
 assert L>F(m)**3/(8*rho**2)+F(m,3)
 for a in range((m*53)//84+1):
  v=m-a*rho
  if v<0:continue
  z=v//sig
  if (a**3*R+v**3/sig**2)/8+(8*max(a,z)+F(1,3))*m+279*(a+z)<L:continue
  B=2**m//3**a
  if B<5: continue
  H,data=blound(a,B)
  if H*R<L: continue
  failed={}
  for (ell,j),v in data.items():
   if v>=L:failed[ell]=min(failed.get(ell,j),j)
  blocks+=len(failed)
  for ell,threshold in failed.items():
   bb=cofactors(B,ell)
   for b in bb:
    num+=1
    if min(J(b),a)<threshold or individual_bnv(a,b)<L:continue
    count+=1
    E,js=worst(a,b)
    if E*R>=L:
     Fupper=F_model(a,b)*R
     if Fupper>=L:bad.append((a,b,J(b),int(Fupper-L)))
 assert not bad,(m,bad[:20])
 print(m,blocks,num,count,flush=True)
print("ODD-103-EXACT-SYLOW-CORE-REPLAY-PASS")
