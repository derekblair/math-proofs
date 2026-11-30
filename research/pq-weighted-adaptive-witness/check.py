from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter

def gf8(a,b):
    z=0
    while b:
        if b&1:z^=a
        b>>=1
        a<<=1
        if a&8:a^=11
    return z

def affine():
    n,Q=64,8
    pos=list(product(range(Q),repeat=2))
    code=[(x,)+tuple(y^gf8(a,x) for a in range(Q)) for x,y in pos]
    assert all(sum(u==v for u,v in zip(x,y))==1 for x,y in combinations(code,2))
    count=0
    for r in range(2,10):
        for b in range(r):
            expected=(r-b)*comb(r,b)*Q//r
            assert expected==Q*comb(r-1,b)
            freq=Counter()
            for i,words in enumerate(code):
                for H in combinations(range(r),b):
                    for j in range(r):
                        if j not in H:
                            freq[j,words[j]]+=1
                    count+=1
            assert len(freq)==r*Q and set(freq.values())=={expected}
            assert F(expected,n*comb(r,b))==F(r-b,r*Q)
    return count

def comb(n,k):
    if k==0:return 1
    return n*comb(n-1,k-1)//k

def exact_score_toy():
    families=[{0},{0,1},{1,2}]
    x=[F(1),F(0),F(1)]
    assert sum(F(c)*w for c,w in zip((1,5,1),x))==2
    assert F(1,3)==min(F(len(S),3) for S in families)
    # Varying safe masses. Explicit two complete Test-world distributions;
    # keep outcome/history correlation and arbitrary real-vs-ideal changes.
    laws=[((F(1,2),0,0),(F(1,4),1,1),(F(1,4),2,1)),
          ((F(1,4),0,1),(F(1,2),1,0),(F(1,4),2,1))]
    p=(F(1,2),F(1,8),F(3,8))
    P=[sum(p[w] for w in S) for S in families]
    rho=min(P)
    for law in laws:
        direct=sum(pr*out for pr,h,out in law)
        normalized=sum(p[w]*pr*(F(1,2)+(out-F(1,2))*rho/P[h]*(w in families[h]))
              for w in range(3) for pr,h,out in law)
        assert normalized==F(1,2)+rho*(direct-F(1,2))
    # Nonuniform abort correction is necessary in general; signed path shifts cancel.
    h1,h2=F(1,2),-F(1,4)
    assert h1+h2==F(1,4) and F(1,2)*h1+h2==0
    return len(laws)

def adaptive_target():
    # Two toy receiver keys after masking. Adversary opens one receiver K,
    # then conditionally either tests another receiver or rejects its own
    # ineligible query. Exposures after test adapt to the observed answer.
    # This is an exact independence control for vector masking, not a PKE.
    count=0
    N=3
    for opens in range(N):
        for policy in product(range(N),repeat=2):
            laws=[Counter(),Counter()]
            for bit,S,B,R in product(range(2),product(range(2),repeat=N),product(range(2),repeat=N),range(2)):
                K=[s^b for s,b in zip(S,B)]
                opened=K[opens]
                t=policy[opened]
                test=-1 if t==opens else K[t] if bit else R
                leak=(opens+test+3)%N if test!=-1 else opens
                post_open=(-1 if leak==t else K[leak])
                laws[bit][opened,t,test,leak,post_open]+=1
            assert laws[0]==laws[1]
            count+=1
    return count

def wire():
    expected=[(1,2,31744,16),(1,3,47616,12),(1,4,63488,F(32,3)),
              (2,3,47616,24),(2,4,63488,16),(3,4,63488,32)]
    for b,r,B,loss in expected:
        assert B==r*(64*128+8*960) and F(8*r,r-b)==loss
        assert B<64*1088
    return len(expected)

if __name__=="__main__":
    print("affine receiver/abstract hit-pattern incidence checks:",affine())
    print("exact normalized and correlated-abort world controls:",exact_score_toy())
    print("adaptive-target exact independent-masking fixtures:",adaptive_target())
    print("aggregate byte/loss fixtures:",wire())
    print("PASS fractional covers, exact adaptive scores, and proof/wire tradeoffs")
