from fractions import Fraction as F
from math import factorial, prod, gcd, ceil
import sys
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
def higman_full(m):
 z=(-3,-2,-1)[m%3];d=(m-z)//3;k=m-d
 return (k*k*d+k*d)//2-d*d-k*k

def higman(m): return higman_full(m)-m-1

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
    D+=40*k; C+=(i+1)*q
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
@lru_cache(4096)
def bits_hi(p):return F((p**512-1).bit_length(),512)
def individual_bnv(a,b):
    ff={**fac(b),3:a}
    H=sum(bits_hi(p)*e**3 for p,e in ff.items())/8
    s=sum(bits_hi(p)*e for p,e in ff.items())
    return H+(8*max(ff.values())+F(1,3))*s+98*sum(ff.values())

r7=F(14,5)
R5=F((5**512-1).bit_length(),512)
assert 7**5>2**14
def gate_two(m,a,c):
    v=m-rho*a-sig*c
    assert v>=0
    z=v//r7
    return (a**3*R+c**3*R5+v**3/r7**2)/8+(8*max(a,c,z)+F(1,3))*m+98*(a+c+z)

def ceil_log(x,p):
 i,Y=0,1
 while Y<x:i,Y=i+1,p*Y
 return i
def base_prime_bound(P,e,b):
 ff=fac(b); ps=tuple(sorted((q for q,t in ff.items() for _ in range(t)),reverse=True))
 def v(q):
    z=0
    while q%P==0:z+=1;q//=P
    return z
 JJ=min(e,sum(v(q**i-1) for q,t in ff.items() for i in range(1,t+1)))
 W={q:ceil_log(q**40,P) for q in ff};W[P]=40
 best=0
 for j in range(JJ+1):
    k=e-j; L=len(ps)+j; seq=ps+(P,)*j; U=40*k
    C=0; D=U*L
    for i,q in enumerate(sorted(seq,reverse=True)):
      C+=(i+1)*U
      U+=W[q]
    coeff=ceil_log(factorial(L)//factorial(j),P)+ceil_log(e+1,P)+ceil_log(JJ+1,P)
    for d in range(1,k+1) if k else [0]:
       val=20*d*k*(k-d)+D*d+C+40*coeff
       best=max(best,val)
 return F(best,40)*F((P**512-1).bit_length(),512)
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
              D+=40*k+U;C+=rf*(40*k+U)+c*(i+1)
              c+=wp.get(p,40)
          extra=extra_base+log3ceil(factorial(L)//factorial(j))
          for d in range(1,k+1) if k else [0]:
              actions=min(40*rf*d*d,40*d*d+d*(U+40))
              val=20*d*k*(k-d)+D*d+C+Fcount+40*extra+actions
              best=max(best,val)
    return F(best,40)
def pure_F(a,q,e):
 scale=40; W=log3ceil(q**scale)
 emax=min(a,sum(ord3(q**i-1) for i in range(1,e+1)))
 extra=2*log3ceil(e+1)+log3ceil(emax+1)+log3ceil(a+1)
 best=0
 for f in range(1,e+1):
  for r in range(1,f+1):
   JF=min(emax,sum(ord3(q**i-1) for i in range(1,r+1)))
   Fcnt=W*(r*f*(f-r)//2)
   for j in range(JF+1):
    k=a-j; L=e-f+j
    S=[q]*(e-f)+[3]*j
    U=scale*k+W*f
    C=r*L*U;D=L*U; K=U
    for i,p in enumerate(S):
       C+=(i+1)*K;K+=(W if p==q else scale)
    mul=extra+log3ceil(factorial(L)//factorial(j)//factorial(e-f))
    for d in range(1,k+1) if k else [0]:
       act=min(scale*r*d*d,scale*d*d+d*(W*f+scale))
       bound=scale*(d*k*(k-d)//2+mul)+D*d+C+Fcnt+act
       best=max(best,bound)
 return F(best,scale)*R

def final_bound(m,a,b):
    L=higman(m)
    if base_prime_bound(3,a,b)<L:return True
    if any(base_prime_bound(p,e,3**a*(b//p**e))<L for p,e in fac(b).items()):return True
    if F_model(a,b)*R<L:return True
    if len(fac(b))==1:
       p,e=next(iter(fac(b).items()))
       if pure_F(a,p,e)<L:return True
    return False
def full_rank_F(a,b):
 ff=fac(b); ps=list(ff)
 wp={p:log3ceil(p**40) for p in ff}
 jm=min(a,J(b))
 roster=prod(1+e*(e+1)//2 for e in ff.values())*(a+1)*(jm+1)
 from math import comb, lcm
 best=0
 lists=[[(0,0)]+[(h,s) for h in range(1,e+1) for s in range(1,h+1)] for e in ff.values()]
 for hs in product(*lists):
  r=max(s for h,s in hs)
  if r==0:continue
  U0=sum(wp[p]*h for p,(h,s) in zip(ps,hs))
  orderF=prod(p**h for p,(h,s) in zip(ps,hs))
  uf=sum(wp[p]*h*s for p,(h,s) in zip(ps,hs))
  autdiv=prod(p**(s*(h-s))*prod(p**s-p**i for i in range(s)) for p,(h,s) in zip(ps,hs))
  sizes={}
  if all(h==s for h,s in hs):
   actual=[(p,h) for p,(h,s) in zip(ps,hs) if h]
   for mask in range(1<<len(actual)):
    chars,degree=1,1
    for i,(p,h) in enumerate(actual):
     if mask>>i&1:
      chars*=p**h-1
      o=1
      while pow(3,o,p)!=1:o+=1
      degree=lcm(degree,o)
    assert chars%degree==0
    sizes[degree]=sizes.get(degree,0)+chars//degree
  def action_classes(d):
   if not sizes: return comb(orderF+d,d)
   coeff=[1]+[0]*d
   for dim,cnt in sizes.items():
    old=coeff
    coeff=[sum(old[q-i*dim]*comb(cnt+i-1,i) for i in range(q//dim+1)) for q in range(d+1)]
   return coeff[d]
  FC=sum(wp[p]*(s*h*(h-s)//2) for p,(h,s) in zip(ps,hs))
  JF=sum(ord3(p**i-1) for p,(h,s) in zip(ps,hs) for i in range(1,s+1))
  odd=tuple(sorted((p for p,(h,s) in zip(ps,hs) for _ in range(ff[p]-h)),reverse=True))
  for j in range(min(a,JF)+1):
   if autdiv%(3**j*prod(odd)):continue
   k=a-j;L=len(odd)+j;start=40*k+U0
   D=L*start;C=r*D;pre=start
   for i,p in enumerate(odd+(3,)*j):
    C+=(i+1)*pre; pre+=wp.get(p,40)
   mul=log3ceil(roster*(factorial(L)//(factorial(j)*prod(factorial(odd.count(p)) for p in set(odd)))))
   for d in range(1,k+1) if k else [0]:
    no_act=all(not h or all((3**i-1)%p for i in range(1,d+1)) for p,(h,s) in zip(ps,hs))
    act=0 if no_act else min(40*r*d*d,40*(d*d+log3ceil(action_classes(d))))
    Aut=min((d+r)*start,40*k*(d+(0 if no_act else 1))+uf)
    base=40*(d*k*(k-d)//2+mul)+FC+act
    if odd and not(len(odd)==1 or odd==(5,5)):
     t=min(L,1+max(j,max((odd.count(p) for p in set(odd)),default=0)))
     baseext=(d+r)*L*start
     best=max(best,base+D*d+C-baseext+min(L*Aut,t*(Aut+start)))
    else:
     q_odd=prod(odd)
     z=len(odd)
     ji_max=0 if not odd else (1 if z==2 else ord3(odd[0]-1))
     mult=log3ceil((min(j,ji_max)+1)*(j+1)*(2 if z==2 else 1))
     for ji in range(min(j,ji_max)+1):
      jj=j-ji
      for t in range(1,jj+1) if jj else [0]:
       base_rel=t*(t+1)//2+t*(jj-t)
       rel=base_rel+z*t+z*(z+1)//2
       inner_actions=min(z*t*t,log3ceil(comb(q_odd+t,t))) if t==jj else z*t*t
       if all(gcd(q_odd,3**i-1)==1 for i in range(1,t+1)):inner_actions=0
       q_type=40*(t*jj*(jj-t)//2+inner_actions)
       g=t+z
       if ji:
        q_type+=(40*jj+log3ceil(q_odd**40))*(g+1)
        rel+=g+1
        base_rel+=t+1
        g+=1
       value=base+q_type+40*mult+Aut*g+start*rel-U0*base_rel
       best=max(best,value)
 return F(best,40)*R
LEVEL=primes_upto(121)
@lru_cache(4096)
def bounds2(p):
    n=(p**512-1).bit_length()
    return F(n-1,512),F(n,512)
def deeper_gate(m,counts,q):
    v=m-sum(bounds2(p)[0]*a for p,a in counts.items())
    z=v//bounds2(q)[0]
    return (sum(bounds2(p)[1]*a**3 for p,a in counts.items())+v**3/bounds2(q)[0]**2)/8+(8*max([z,*counts.values()])+F(1,3))*m+98*(sum(counts.values())+z)
lo, hi = (map(int, sys.argv[1:]) if len(sys.argv)>1 else (14,39))
assert 14 <= lo <= hi <= 236
def residual_upper(a,b):
    costs=[individual_bnv(a,b),base_prime_bound(3,a,b),F_model(a,b)*R,full_rank_F(a,b)]
    costs += [base_prime_bound(p,e,3**a*(b//p**e)) for p,e in fac(b).items()]
    if len(fac(b))==1:
        p,e=next(iter(fac(b).items()));costs.append(pure_F(a,p,e))
    if (a,b)==(7,7):
        M=3**6*7
        costs.append((9310*3**49+504*3**30*6*M+2*M**8).bit_length())
    if (a,b)==(4,5**8):
        costs.append((15*8*5**(64+4*8*8)+7*5**(42+4*7*7)*(5**7*81)**12).bit_length())
    return ceil(min(costs))

for m in range(lo,hi+1):
 L=higman(m);bad=[];num=0;blocks=0;large=[]
 # Pure powers handled by the independent prime-power packet.
 def literal(a,b):
  if a==7 and b==7 and m>=14:
   A=9310*3**49; M=3**6*7
   return A+504*3**30*6*M+2*M**8 < 2**L
  if a==4 and b==5**8 and m>=25:
   return 15*8*5**(64+4*8*8)+7*5**(42+4*7*7)*(5**7*81)**12<2**L
  if individual_bnv(a,b)<L or final_bound(m,a,b):return True
  return full_rank_F(a,b)<L
 def peel(a,T,pos,prod_b,counts):
  if T<2000 or pos==len(LEVEL)-1:
   if T>=4000000:bad.append(('large',a,prod_b,T)); return
   for t in range(1,T+1,2):
    if t%3 and all(t%p for p in LEVEL[:pos]) and not literal(a,prod_b*t):
     bad.append((a,prod_b*t))
   return
  p=LEVEL[pos]; nxt=LEVEL[pos+1]
  for d in range(fl(T,p)+1):
   C={**counts,p:d};U=T//p**d
   if deeper_gate(m,C,nxt)<L:continue

   peel(a,U,pos+1,prod_b*p**d,C)
 for a in range(fl(2**m,3)+1):
  v=m-a*rho
  if v<0:continue
  z=v//sig
  if (a**3*R+v**3/sig**2)/8+(8*max(a,z)+F(1,3))*m+98*(a+z)<L:continue
  B=2**m//3**a
  if B<5:continue
  H,data=blound(a,B)
  if H*R<L:continue
  if B>=10**9:
   large.append((a,B))
   peel(a,B,0,1,{3:a})
   continue
  failed={}
  for (ell,j),v in data.items():
   if v>=L:failed[ell]=min(failed.get(ell,j),j)
  blocks+=len(failed)
  for ell,threshold in failed.items():
   for b in cofactors(B,ell):
    num+=1
    if min(J(b),a)>=threshold and not literal(a,b):bad.append((a,b))
 assert all(len(ab)==2 for ab in bad),(m,bad[:10])
 residual=sorted(set(bad))
 score=F(1,4)
 for a,b in residual:
    deficit=higman_full(m)-residual_upper(a,b)
    score+=F(1,2**deficit) if deficit>=0 else 2**(-deficit)
 assert score<1,(m,residual,score)
 print(m,blocks,num,len(large),len(residual),score,flush=True)
print("CUMULATIVE-ODD-MIXED-EXACT-PASS")
