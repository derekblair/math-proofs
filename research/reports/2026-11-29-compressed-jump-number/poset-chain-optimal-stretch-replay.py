from fractions import Fraction as F
from itertools import permutations
from math import comb

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def atom(m,s,y,d):
    return F(C(y+d-1,d-1)*C(m-y+s-d-1,s-d),C(m+s-1,s))

def check_counts(k,n,spans,pred,d,x):
    m=d*(n+1)
    levels=[(d*l,d*(u+1)-1) for l,u in spans]
    valid=[]
    for p in permutations(range(k)):
        used=0
        for q in p:
            if pred[q]&~used:
                break
            used|=1<<q
        else:
            valid.append(p)
    def count(max_x):
        ans=0
        for p in valid:
            # For a fixed order, count assignments of weakly increasing gaps
            # directly. There are m terms for the last chosen gap.
            prev=None
            for z in p:
                lo,hi=levels[z]
                if z==x:hi=min(hi,max_x)
                if prev is None:
                    prev=[int(lo<=g<=hi) for g in range(m)]
                else:
                    a=0; new=[0]*m
                    for g in range(m):
                        a+=prev[g]
                        if lo<=g<=hi:new[g]=a
                    prev=new
            ans+=sum(prev)
        return ans
    all_count=count(m-1)
    cum=[count(j-1) for j in range(1,m)]
    return all_count,cum,max(min(q,all_count-q) for q in cum)

def main():
    checked=0
    for m in range(6,21):
        for s in range(m,2*m-2):
            for y in range(1,m-1):
                for d in range(1,s+1):
                    assert atom(m,s,y,d)<F(1,3)
                    checked+=1
    assert max(atom(5,5,y,r) for y in range(1,4) for r in range(1,6))==F(20,63)
    eq=[]
    for s in range(1,5):
        for d in range(1,s+1):
            u=atom(4,s,0,d); v=u+atom(4,s,1,d)
            b=F(4,5)*u+F(2,5)
            assert v<=b
            if v==b:eq.append((s,d,u,v))
    assert eq==[(3,1,F(1,2),F(4,5)),(4,1,F(4,7),F(6,7)),(4,2,F(2,7),F(22,35))]
    assert check_counts(5,1,[(0,0)]*4+[(0,1)],[0,1,2,2,2],4,1)==(616,[200,416,560,616,616,616,616],200)
    assert check_counts(6,0,[(0,0)]*6,[(1<<i)-1 for i in range(6)],5,1)==(210,[70,140,185,205],70)
    k7=check_counts(7,1,[(1,1),(1,1),(0,1),(1,1),(0,0),(1,1),(1,1)],[0,1,3,2,0,12,31],5,1)
    assert k7[0]==4200 and k7[2]==1400
    # Five exact small-side envelopes in the unbounded interior proof.
    for L,r in [(3,1),(4,1),(4,2),(5,2),(6,3)]:
        ratio=F(1)
        for i in range(L):ratio*=F(40,40-i)
        assert C(L,r)*F(r,L)**r*F(L-r,L)**(L-r)*ratio<F(1,2)
    assert F(3,4)**4>F(1,4) and F(1,2)*F(4,5)**3>F(1,4)
    endpoints=0
    for m in range(4,101):
        c=F(m-1,5); p0=(m-1-c)/(2*m-2-c); s0=m-1-c
        assert p0==F(4,9)
        for k in range(m,2*m-2):
            assert F(k*(k-1),(m+k-1)*(m+k-2))<=p0
            for s in range(int(s0)+1,k+1):
                t=k-s
                R=F(s*(m+t),(m+s-1)*(t+1))
                assert (F(s,m+s-1)-p0)/(1-2*p0)<R
                endpoints+=1
    print(dict(finite_interior_atoms=checked,endpoint_cohorts=endpoints,
               k5=(616,200),k6=(210,70),k7=k7))

if __name__=="__main__":
    main()
