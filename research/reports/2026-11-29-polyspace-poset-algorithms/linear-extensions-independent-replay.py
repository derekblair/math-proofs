from math import comb, factorial
from functools import cache
import random

def bp(S):
    while S:
        p=S & -S;yield p;S^=p

def F(pred,Q,A):
    q=Q.bit_count();a=A.bit_count()
    if q==0:return [factorial(j)*comb(a,j) for j in range(a+1)]
    if q==1:
        p=Q; d=sum(bool(pred[x.bit_length()-1]&p) for x in bp(A))
        return [sum(comb(d,t)*comb(a-d,j-t)*factorial(j+1)//(t+1) for t in range(max(0,j-a+d),min(j,d)+1)) for j in range(a+1)]
    ans=[0]*(a+1)
    L=Q
    half=q//2
    while L:
        R=Q^L
        if L.bit_count()==half and all(not(pred[x.bit_length()-1]&R) for x in bp(L)):
            E=sum(x for x in bp(A) if not(pred[x.bit_length()-1]&R))
            B=A^E
            U=F(pred,L,E);V=F(pred,R,B)
            for i,u in enumerate(U):
                for r,v in enumerate(V):
                    for j in range(len(U)-i):
                        ans[i+r+j]+=u*v*comb(len(U)-1-i,j)*factorial(R.bit_count()+r+j-1)//factorial(R.bit_count()+r-1)
        L=(L-1)&Q
    return ans

def brute(pred,Q,A):
    n=len(pred)
    @cache
    def go(S):
        if not S:return 1
        return sum(go(S^x) for x in bp(S) if not pred[x.bit_length()-1]&S)
    out=[0]*(A.bit_count()+1)
    S=A
    while True:
        out[S.bit_count()]+=go(Q|S)
        if S==0:break
        S=(S-1)&A
    return out

def close(P):
    P=P[:]
    for i in range(len(P)):
        for j in range(i):
            if P[i]>>j&1:P[i]|=P[j]
    return P

tests=0
for n in range(6):
  for q in range(n+1):
    edges=[(i,j) for i in range(n) for j in range(min(i,q))]
    for bits in range(1<<len(edges)):
      P=[0]*n
      for t,(i,j) in enumerate(edges):
        if bits>>t&1:P[i]|=1<<j
      P=close(P);Q=(1<<q)-1;A=((1<<n)-1)^Q
      assert F(P,Q,A)==brute(P,Q,A),(P,Q,A)
      tests+=1
rng=random.Random(187)
for _ in range(500):
    n=rng.randrange(3,11);q=rng.randrange(n+1); density=rng.random()
    P=close([sum(1<<j for j in range(min(i,q)) if rng.random()<density) for i in range(n)])
    Q=(1<<q)-1;A=((1<<n)-1)^Q
    assert F(P,Q,A)==brute(P,Q,A),(P,Q,A)
    tests+=1
print(tests,'whole-vector comparisons')
