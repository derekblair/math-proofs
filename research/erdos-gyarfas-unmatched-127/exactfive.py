from itertools import combinations,product
from functools import cache
def d(x):return x>=4 and x&(x-1)==0
def universe(n):
    return [s for s in range(3,n) if not any(d(s+j) for j in [3,5,6,8])]
def add(S,T):return {x+y for x in S for y in T}
def hits(T,J):return all(any(d(x+j) for x in T) for j in J)
@cache
def windows(n,m):
 N=2*(n+m)+13;K=(N-1)//(min(n,m)-1)
 out=[]
 for r,s in product(range(K+1),repeat=2):
  k=r+s;M=r*n+s*m
  if k<2 or M-k>=N:continue
  J=[j for j in range(k+1) if M-k+j<N]+([k+1] if 2*M+1<N else [])
  out.append((r,s,J))
 return K,out
def test(X,Y,n,m):
 if not hits(X,(0,1,2,4)) or not hits(Y,(0,1,2,4)):return False
 if not hits(add(X,Y),(0,1,2,3,4,5,7)):return False
 K,C=windows(n,m)
 W=[{0},set(X)];Z=[{0},set(Y)]
 for k in range(2,K+1):W.append(add(W[-1],X));Z.append(add(Z[-1],Y))
 for r,s,J in C:
  if not hits(add(W[r],Z[s]),J):return False
 return True
def solve(n,m):
 A=universe(n);B=universe(m);cases=[]
 for X in combinations(A,5):
  Y=tuple(y for y in B if not any(d(x+y+j) for x in X for j in (6,8,9)))
  if test(X,Y,n,m):
   cases.append((X,Y))
 return cases
if __name__=='__main__':
 for n,m in [(25,31),(31,25)]:
  S=solve(n,m);print(n,m,len(S),flush=True)
  with open(f'profiles{n}.txt','w') as f:
   for x,y in S: print(x,y);print(*x,file=f)
