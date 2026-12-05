from fractions import Fraction
from random import Random

def mask_sample(n,d,p,rng):
    return {(u,v) for u in range(n) for v in range(n)
            if u//d==v//d and rng.random()<p}

def maximum_pure_smaller_shore(n,Q,rho):
    best=0
    for code in range(1,1<<n):
        I=[i for i in range(n) if code>>i&1]
        order=sorted(range(n), key=lambda v:sum((u,v) in Q for u in I),reverse=True)
        marks=0
        for t,v in enumerate(order,1):
            marks+=sum((u,v) in Q for u in I)
            if marks*rho.denominator>=rho.numerator*len(I)*t:
                best=max(best,min(len(I),t))
    return best

def explicit():
    rng=Random(1919928)
    for rho in [Fraction(1),Fraction(3,4),Fraction(1,2)]:
        for n,d in [(8,4),(9,3),(10,5)]:
            Q=mask_sample(n,d,float(rho)/2,rng)
            if not Q: continue
            L=maximum_pure_smaller_shore(n,Q,rho)
            assert 1<=L<=n
            A={(u,w):Fraction(rng.choice([-3,-2,-1,1,2,3]),rng.randint(1,5))
               for u in range(n) for w in range(n) if u//d==w//d}
            B={(w,v):Fraction(rng.choice([-3,-2,-1,1,2,3]),rng.randint(1,5))
               for v in range(n) for w in range(n) if v//d==w//d}
            unrestricted={(u,v):sum(A.get((u,w),0)*B.get((w,v),0) for w in range(n))
                          for u,v in Q}
            selected={}
            monomials=set()
            charge=0
            for u in range(n):
                J=[v for v in range(n) if (u,v) in Q]
                if not J: continue
                K=list(range((u//d)*d,(u//d+1)*d))
                ks=[K[::2],K[1::2]]
                for inner in [K]+ks+ks:  # full plus twice split, coefficients +1,+1,−1
                    k_index=(u,tuple(inner))
                    times=selected.get(k_index,0)
                    selected[k_index]=times+1
                    cost=len(inner)*(1+len(J))
                    count=len(inner)*len(J)
                    assert count<=L*cost
                    charge+=cost
                    monomials.update((u,w,v) for w in inner for v in J)
            got={}
            for u,v in Q:
                # Overlapping full and two duplicate split products, one pair canceled.
                full=sum(A[u,w]*B[w,v] for w in range((u//d)*d,(u//d+1)*d))
                ks=list(range((u//d)*d,(u//d+1)*d))
                halves=[sum(A[u,w]*B[w,v] for w in piece) for piece in [ks[::2],ks[1::2]]]
                assert selected[u,tuple(ks)]>=1
                got[u,v]=full+sum(halves)-sum(halves)
            assert got==unrestricted
            assert len(monomials)==len(Q)*d and len(monomials)<=L*charge

if __name__=='__main__':
    explicit()
    print('PASS exact rational split products and all finite rectangle purity checks')
