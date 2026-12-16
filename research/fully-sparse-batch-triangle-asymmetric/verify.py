from itertools import combinations
from fractions import Fraction as F
from random import Random
from collections import defaultdict
from bisect import bisect_right

def omega(sh):
    a,b,c=sorted(sh,reverse=True)
    if a+b==0:return 0
    if c<=a*b/(a+b):return a+b
    return (a+b+c)/2+(a*b/c+a*c/b+b*c/a)/4

theta=F(9,10)
for r,s in ((F(1),F(13,10)),(F(21,20),F(79,60)),(F(11,10),F(667,500))):
    left=max(s-theta,r-theta); right=min(1,r-s+1); p=1+theta-s
    assert left<=right
    assert max(omega((a,p,r-a)) for a in [left,right])<=s

def prod(X,Y):
    R=defaultdict(int)
    for (u,v),a in X.items():
        for (k,w),d in Y.items():
            if v==k:R[u,w]+=a*d
    return {e:v for e,v in R.items() if v}

def literal(A,n):
    return sum(A.get((u,v),0)*A.get((u,w),0)*A.get((v,w),0)
               for u,v,w in combinations(range(n),3))

rng=Random(5483)
for _ in range(1200):
    n=rng.randrange(3,13)
    def sample():
        X={}
        for u,v in combinations(range(n),2):
            x=rng.randrange(-3,4)
            if rng.randrange(2) and x:
                X[u,v]=X[v,u]=x
        return X
    A,B=sample(),sample()
    D={e:B.get(e,0)-A.get(e,0) for e in A.keys()|B.keys() if B.get(e,0)!=A.get(e,0)}
    W=[[0]*n for i in range(n)]
    L=defaultdict(list); R=defaultdict(list)
    for (u,v),w in A.items(): L[v].append((u,w))
    for (v,w),x in D.items(): R[v].append((w,x))
    order=sorted((v for v in range(n) if L[v] and R[v]),
                 key=lambda v:(-F(len(L[v])*len(R[v]),max(1,min(len(B),len(L[v])*len(R[v])))),v))
    costs=[0]
    for v in order: costs.append(costs[-1]+min(len(B),len(L[v])*len(R[v])))
    prev=None
    for k in range(len(order)+1):
        J=set(order[:k])
        structural=set()
        for v in order[k:]:
            structural.update((u,w) for u,a in L[v] for w,d in R[v])
        if prev is not None: assert structural<=prev
        prev=structural
        x={e:w for e,w in A.items() if e[1] not in J}
        y={e:w for e,w in D.items() if e[0] not in J}
        P=prod(x,y)
        assert P.keys()<=structural
        C0=0
        for v in J:
            aa,dd=dict(L[v]),dict(R[v])
            if len(aa)*len(dd)<=len(B):
                C0+=sum(a*d*B.get((u,w),0) for u,a in aa.items() for w,d in dd.items())
            else:
                C0+=sum(b*aa.get(u,0)*dd.get(w,0) for (u,w),b in B.items())
        C1=sum(w*B.get(e,0) for e,w in P.items())
        assert F(C0+C1,2)+literal(D,n)==literal(B,n)-literal(A,n)
        if costs[k]>0:
            budget=1<<(costs[k]-1).bit_length()
            j=bisect_right(costs,budget)-1
            assert j>=k and costs[j]<2*costs[k]
print('3 exact rectangular endpoint pairs and 1,200 signed graphs with every center prefix verified')
