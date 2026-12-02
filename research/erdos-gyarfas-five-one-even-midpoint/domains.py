from itertools import combinations,combinations_with_replacement,product
from collections import Counter
import sys
def D(x): return x>=4 and x&(x-1)==0
def geometric(S):
 L=S[-1]; A={L-s for s in S[:-1]}; e=next(x for x in A if not x&1)
 p=3 if (not e%2 and (e//2)%2 and {e//2,3*e//2}<=A) else 2 if any(x+y in A for x,y in combinations_with_replacement(A,2)) else 1
 C=Q=0
 for d in sorted(A):
  t=p if 2*d in A else 1
  if d+1<=L and not D(d+2):
   C+=t*(1+int(e//2+1<=min(d,L-d-1) and not D(e+4)))
  k=next((x for x in (2,4,8,16,32,64,128) if x+d<=L and not D(2*x+d)),None)
  if k:
   w=k+d
   use=[x for x in (d-e//2,d) if x>=max(1,2*w-L)]
   if len(use)==2 and use[1]==use[0]+1:use.pop()
   Q+=t*min(1+len(use),1+(L-w)//2)
 return (2*C+4*Q,p)
def domain():
 V=range(2,192)
 A=[x for x in V if D(x)]
 B=[x for x in V if D(x+1)]
 C=[x for x in V if D(x+2)]
 S=set()
 for a,b,c in product(A,B,C):
  assert len({a,b,c})==3
  for u,v in combinations(V,2):
   if u in (a,b,c) or v in (a,b,c):continue
   L=max(a,b,c,u,v)
   if sum(x%2==L%2 for x in (a,b,c,u,v))!=2: continue
   # S+S+1 includes dyadic iff at least one opposite-parity pair does.
   s=tuple(sorted((a,b,c,u,v)))
   if any(D(x+y+1) for x,y in combinations(s,2)):S.add(s)
 return S
if __name__=='__main__':
 n=0; count=Counter()
 for S in sorted(domain()):
  lim,p=geometric(S);n+=1
  if S[-1]>=lim:continue
  count[p]+=1
  print(*S,p,lim)
 print('raw',n,'after caps',sum(count.values()),'by p',count,file=sys.stderr)
