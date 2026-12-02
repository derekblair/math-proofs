"""Compare the conditional rank formulas with literal ideal counts."""
from functools import lru_cache
from itertools import pairwise
from random import Random
from fractions import Fraction as F

def system(lo,hi,blocks,extra):
    # Four actual anchors at marks 1,2,3,4; marks 0 and 5 are boundary constants.
    pred=[0,1,2,4]
    def add(a,b,k):
        ids=list(range(len(pred),len(pred)+k))
        for i,x in enumerate(ids):
            need=(1<<(a-1) if a else 0)|(1<<ids[i-1] if i else 0)
            pred.append(need)
            if b<5:pred[b-1]|=1<<x
        return ids
    x=add(lo,hi,1)[0]
    ys=[(a,b,add(a,b,k)) for a,b,k in blocks]
    for a,b,k in extra:add(a,b,k)
    return pred,x,ys

def count(P):
    n=len(P); ALL=(1<<n)-1
    @lru_cache(None)
    def step(S):
        if S==ALL:return 1
        return sum(step(S|1<<i) for i,p in enumerate(P) if not S>>i&1 and not p&~S)
    return step(0)

def replay(seed):
    rng=Random(seed);comparisons=0
    for i in range(100):
        L=rng.randrange(0,4); H=rng.randrange(L+2,6)
        M=3 if i%3==0 else 2
        cut=sorted({L,H,rng.randrange(L+1,H)})
        A=[(l,h,M+(rng.randrange(2) if i%3 else 0)) for l,h in pairwise(cut)]
        if i%2:A.append((L,H-1,M))
        if i%5==0:A[0]=(A[0][0],A[0][1],1)
        E=[(a,rng.randrange(a+1,6),1) for a in [rng.randrange(5)]]
        P,x,parts=system(L,H,A,E); D=count(P); assert D
        def probability(y):
            Q=P.copy();Q[y]|=1<<x
            return F(count(Q),D)
        C={0:F(0),5:F(1)}
        C.update((a,probability(a-1)) for a in range(1,5))
        assert C[L]==0 and C[H]==1
        good=[]
        for a,b,yz in parts:
            m=len(yz)
            for r,y in enumerate(yz,1):
                p=probability(y);want=((m+1-r)*C[a]+r*C[b])/(m+1)
                assert p==want
                good.append(p)
                comparisons+=1
        assert any(F(1,3)<=p<=F(2,3) for p in good+[C[a] for a in range(1,5)])
        if all(len(y)>=M for _,_,y in parts):
            beta=F(M,2*(M+1))
            assert any(beta<=p<=1-beta for p in good)
    return comparisons

if __name__=='__main__':print('100 literal posets;',replay(488391),'exact rank-mixture identities')
