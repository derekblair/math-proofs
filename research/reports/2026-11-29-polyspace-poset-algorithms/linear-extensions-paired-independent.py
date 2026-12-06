from fractions import Fraction as R
from math import factorial,lcm
from functools import lru_cache
from itertools import product
from random import Random

def count(P,H,components):
 n=len(P);h=len(H);D=lcm(*range(1,n+1))
 qpred=[sum(1<<j for j,y in enumerate(H) if P[x]>>y&1) for x in H]
 def bound(x,up):
  M=sum(1<<j for j,y in enumerate(H) if ((P[y]>>x&1) if up else (P[x]>>y&1)))
  return (up,M)
 def local(c):
  a=c[0];l,u=bound(a,False),bound(a,True)
  if len(c)==1:return [(2,(u,),None),( -2,(l,),None)]
  b=c[1]; L,U=bound(b,False),bound(b,True)
  return [(2,(u,U),None),(-2,(l,U),None),(2,(l,L),None),
          (-2,(u,L),(u,L,False)),(-1,(u,u),(u,L,True)),(-1,(L,L),(u,L,True))]
 # Compute 2^#components*D^h times integral.
 val=0
 for choices in product(*(local(c) for c in components)):
  coef=1
  for coeff,exps,gate in choices:
   coef*=coeff
   if (False,0) in exps:coef=0;break
   if gate and (not gate[0][1] or not gate[1][1]) and not gate[2]:coef=0;break
  if not coef:continue
  def f(S):
   if S==(1<<h)-1:return 1
   ans=0
   for j in range(h):
    if S>>j&1 or qpred[j]&~S:continue
    V=S|1<<j
    if any(g and g[0][1] and g[1][1] and (g[0][1]&V) and not(g[0][1]&S) and (not(g[1][1]&~S))!=g[2] for _,_,g in choices):continue
    d=V.bit_count()+sum(bool(M&V) if up else not(M&~V) for _,e,_ in choices for up,M in e if M)
    ans+=D//d*f(V)
   return ans
  val+=coef*f(0)
 ans,rem=divmod(val*factorial(n),2**len(components)*D**h)
 assert rem==0
 return ans
def raw(P):
 n=len(P)
 @lru_cache(None)
 def f(S):
  if S==(1<<n)-1:return 1
  return sum(f(S|1<<i) for i in range(n) if not S>>i&1 and not P[i]&~S)
 return f(0)
def test():
 rand=Random(88831);N=0
 for n in range(1,10):
  L=[(i,j) for j in range(n) for i in range(j)]
  pool=range(1<<len(L)) if n<=4 else (rand.randrange(1<<len(L)) for _ in range(95))
  for z in pool:
   P=[0]*n
   for k,(i,j) in enumerate(L):
    if z>>k&1:P[j]|=(1<<i)|P[i]
   order=list(range(n));rand.shuffle(order)
   H=set(order);C=[]
   def edge(i,j):return i!=j and (P[max(i,j)]>>min(i,j)&1)
   for i in order:
    if i not in H or any(edge(i,x) for c in C for x in c):continue
    H.remove(i);C.append((i,))
    for j in sorted(H):
     if edge(i,j) and all(not edge(j,x) for c in C[:-1] for x in c):
      H.remove(j);C[-1]=tuple(sorted((i,j)));break
   assert set(H).isdisjoint(x for c in C for x in c)
   assert count(P,sorted(H),C)==raw(P),(P,H,C)
   N+=1
 # Coincident core extrema; strict negative gap; strict positive gap;
 # one constant, and two constants.  Core labels are in fixed natural order.
 for P,H,C in [
  ([0,1,3],[1],[(0,2)]),
  ([0,1,3,7],[1,2],[(0,3)]),
  ([0,0,3,3],[0,3],[(1,2)]),
  ([0,0,1,7],[0,1],[(2,3)]),
  ([0,1],[],[(0,1)])]:
  assert count(P,H,C)==raw(P);N+=1
 print(N,'exact paired-volume comparisons')
if __name__=='__main__':
 c=R(3094,1250) # 2.4752
 assert 2**60*R(8,3)**13<c**60
 assert R(5,2)**4*R(24,25)<c**4
 assert 2**116*R(3,2)**25<c**100
 assert R(5,2)**300*R(24,25)**65*R(35,36)**12<c**300
 test()
