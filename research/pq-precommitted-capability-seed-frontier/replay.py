"""Exact finite checks of abstract collision/distinguishability, not a deployed interface."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

def permuted_pair(counts):
    n=sum(counts)
    return F(sum(c*(c-1) for c in counts),n*(n-1))

def construction(k,m,q):
    N,L=2**k,2**m;rho=N//L
    assert rho>=2 and L>=2 and q>=1
    if q<=rho:
        p=F(1,q);d=isqrt(N*q*(L-1))//L
    else:
        p=F(L-1,L*rho);d=rho
    A=[rho]*L;B=[rho+d]*(L//2)+[rho-d]*(L//2)
    assert sum(A)==sum(B)==N and 0<d<=rho
    c=(1-p)*permuted_pair(A)+p*permuted_pair(B)
    assert c<=F(1,L)
    bias=sum(abs(F(b,N)-F(1,L)) for b in B)/2
    expected=bias*(1-(1-p)**q)
    return A,B,p,c,bias,expected

def permutations_with_counts(C):
    A=[0]*sum(C);D=list(C)
    def fill(i):
        if i==len(A):
            yield tuple(A);return
        for c,v in enumerate(D):
            if v:
                D[c]-=1;A[i]=c
                yield from fill(i+1)
                D[c]+=1
    yield from fill(0)

def explicit(k,m,q):
    A,B,p,c,bias,want=construction(k,m,q)
    n=sum(A)
    for Z in (A,B):
        D=list(permutations_with_counts(Z))
        for a,b in combinations(range(n),2):
            exact=F(sum(f[a]==f[b] for f in D),len(D))
            assert exact==permuted_pair(Z)
    acc=F(0)
    for bits in product([0,1],repeat=q):
        num=sum(bits)
        acc+=p**num*(1-p)**(q-num)*bool(num)*bias
    assert acc==want
    # Independent uniform group, adaptive in its group only: cap and TV.
    K=3;Q=K*q;tv=F(0)
    if Q<=12:
        for X in product([0,1],repeat=Q):
            k1=sum(X)
            weights=[F(0)]*Q
            for g in range(K):
                block=range(g*q,(g+1)*q)
                i=next((i for i in block if X[i]),block.start)
                weights[i]=F(1,K)
            assert sum(weights)==1 and max(weights)==F(1,K)
            tv+=p**k1*(1-p)**(Q-k1)*bias*sum(a*b for a,b in zip(X,weights))
        assert tv==want
    return c,want

def tests():
    for k,m,q in ((3,1,1),(3,1,2),(3,2,2),(3,2,3),(3,2,4)):
        print(k,m,q,*map(str,explicit(k,m,q)))
    # Scaling checks are exact comparisons; c=1/10 works everywhere here.
    seen=0
    for k in range(3,15):
        for m in range(1,k):
            N,L=2**k,2**m;rho=N//L
            for q in {1,2,3,rho//2,rho,rho+1,2*rho} - {0}:
                _,_,_,_,_,D=construction(k,m,q)
                assert D*D>=F(1,100)*min(F(1),F(q,rho))
                seen+=1
    print('PASS',seen,'exact scaling points; labelled bucket and private-group finite controls')
if __name__=='__main__':tests()
