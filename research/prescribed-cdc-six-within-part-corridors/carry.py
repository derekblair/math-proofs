from itertools import permutations
from functools import lru_cache
def entries(z):
 while z:
  u=z&-z;yield u.bit_length()-1;z^=u

def data(s):
 L=(0,2,1,3);R=(0,3,1,2);tau=(0,1,3,2)
 def image(K,v):return sum(K[v>>(2*i)&3]<<(2*i) for i in range(s-1))
 pair=[]
 for i in range(s):
  for j in range(i+1,s):
   a=sum(1<<(2*(x-1)) for x in (i,j) if x)
   pair.append((a,2*a))
 def pure(Q):
  return any(all(Q>>(u^a)&1 and Q>>(u^b)&1 for u in entries(Q)) for a,b in pair)
 seed=[1]+[1<<(1<<(2*i)) for i in range(s-1)]
 seen=set(seed); ix=0
 while ix<len(seed):
  F=seed[ix]
  for Q in seed[:ix+1]:
   n=0
   for f in entries(F):
    for q in entries(Q):
     x=image(L,f)^image(R,q)
     n|=(1<<x)|(1<<image(tau,x))
   if n not in seen and not pure(n):
    seen.add(n);seed.append(n)
  ix+=1
 return sorted(seen)

def setmodel(s):
 qdata=data(s)
 I=(0,1,2,3);L=(0,2,1,3);R=(0,3,1,2);T=(0,1,3,2)
 P=[(0,)+p for p in permutations((1,2,3))]
 n=1<<(2*s-2)
 def val(K,t):return sum(K[t>>(2*i)&3]<<(2*i) for i in range(s-1))
 def mk(K,t):return P.index(K)*n+t
 def comp(K,p):return tuple(K[i] for i in p)
 D=[[mk(comp(K,p),t^val(K,c)) for p in P for c in range(n)]
    for K in P for t in range(n)]
 # xor-translate on low group bits separately within each palette permutation block
 H=[]
 for i in range(s):
  for j in range(i+1,s):
   d=sum(1<<(2*(k-1)) for k in (i,j) if k)
   b=d*2
   H.append(tuple(D[mk(I,v)] for v in (d,b)))
 ops=[tuple({mk(L,val(R,u)) for u in entries(Q)}|{mk(R,val(L,u)) for u in entries(Q)}) for Q in qdata]
 singles={k:next(entries(Q)) for k,Q in enumerate(qdata) if Q.bit_count()==1}
 @lru_cache(None)
 def rich(S):
  nodes=list(entries(S))
  return any(all((S>>t[x])&1 for x in nodes for t in h) for h in H)
 @lru_cache(None)
 def add(S,k):
  n=0
  for g in ops[k]:
   for i in entries(S): n|=1<<D[g][i]
  return n
 return (qdata,singles,(1<<mk(I,0))|(1<<mk(T,0)),rich,add)
if __name__=='__main__':
 import sys
 s=int(sys.argv[1])
 assert s in (2,3)
 qs,mons,start,rich,add=setmodel(s)
 if s==2:assert qs==[1,2,12,13,14]
 if s==3:assert len(qs)==70
 layer={(start,-1,0)};counts=[1]
 for k in range(1,11):
  new=set()
  for S,last,num in layer:
   for j in range(len(qs)):
    m=0
    if j in mons:
     m=num+1 if last==j else 1
     if m>2:continue
    N=add(S,j)
    if rich(N) or (N==S and j not in mons):continue
    new.add((N,j if m else -1,m))
  counts.append(len(new))
  if not new:break
  layer=new
 if s==2:
  assert len(counts)==7 and counts[-1]==0
 else:
  assert counts==[1,70,550,1279,1434,1203,697,349,126,45,0]
 print("s",s,"local alphabet",len(qs),"exact paired-affine layer sizes",counts)
