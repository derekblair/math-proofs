"""Exact finite controls for product-source and replicated-group mathematics only."""
from collections import Counter
from itertools import combinations, product
from math import comb
import random

def vol(n,r):
    return sum(comb(n,k) for k in range(r+1))

def exact_cube_fibers():
    tests=0
    for n in range(1,5):
        universe=(1<<(1<<n))-1
        for d in range(1,n+1):
            far=[sum(1<<y for y in range(1<<n) if (x^y).bit_count()>=d)
                 for x in range(1<<n)]
            parts=[universe]*(1<<(1<<n))
            peak=0
            for A in range(1,len(parts)):
                bit=A&-A
                parts[A]=parts[A^bit]&far[bit.bit_length()-1]
                peak=max(peak,min(A.bit_count(),parts[A].bit_count()))
                tests+=1
            lo=(n-d)//2
            hi=(n-d+1)//2
            assert vol(n,lo)<=peak<=vol(n,hi)
    print("binary cross-fiber exhaustive:",tests,"nonempty subsets, dimensions <=4")

def constructive_cover():
    cases=0
    for n,q,e in ((4,3,0),(5,4,1),(6,4,1),(6,5,0)):
        d=n-q+2*e+1
        r=(n-d)//2
        full=(1<<n)-1
        centers=[]
        assigned={}
        for x in range(1<<n):
            if x in assigned:
                continue
            k=len(centers)
            centers.append(x)
            for y in range(1<<n):
                if y in assigned:
                    continue
                if (y^x).bit_count()<=r:
                    assigned[y]=(k,0)
                elif (y^(x^full)).bit_count()<=r:
                    assigned[y]=(k,1)
        assert len(assigned)==1<<n
        cnt=Counter(assigned.values())
        assert all(cnt[k,0]==cnt[k,1] for k in range(len(centers)))
        for S in combinations(range(n),q):
            possible={}
            errors=[sum(1<<i for i in F) for j in range(e+1) for F in combinations(S,j)]
            profile=sum(1<<i for i in S)
            for x,(w,K) in assigned.items():
                for E in errors:
                    h=(w,(x&profile)^E)
                    assert possible.setdefault(h,K)==K
                    cases+=1
    print("complement covering code: exact balance and",cases,"legal receive cases")

def weights(n,m):
    a,r=divmod(n,m)
    return [a+1]*r+[a]*(m-r)

def fixture_costs():
    rows=[]
    for m in range(5,65):
        top=sum(weights(64,m)[:4])
        q=25+top
        if q<=56:
            cost=(m+q)*1088+(m-5)*32+3325
            rows.append((cost,m,q))
    assert sorted(rows)[0]==(65693,16,41)
    assert {(m,q) for _,m,q in rows if m+q<58}=={(16,41)}
    assert 58*1088+3325==66429 and 66*1088+3325==75133
    assert sum(x[0]==65693 for x in rows)==1
    assert min(row[1] for row in rows)==9
    assert 9*1088+128+3325+56*1088==74173
    assert [m for _,m,q in rows if q<=29]==[64]
    print("replicated group exact fixture: q41,m16,65,693; q56,m9,74,173")

def evalp(p,x):
    y=0
    for c in reversed(p):
        y=(y*x+c)%251
    return y

def lagrange(points): # return coefficients
    a=[0]*len(points)
    for i,y in points:
        p,den=[1],1
        for j,_ in points:
            if j==i:
                continue
            den=den*(i-j)%251
            c=[0]*(len(p)+1)
            for k,v in enumerate(p):
                c[k]=(c[k]-j*v)%251
                c[k+1]=(c[k+1]+v)%251
            p=c
        for k,v in enumerate(p):
            a[k]=(a[k]+v*y*pow(den,-1,251))%251
    return a

def grouped_synthetic():
    rng=random.Random(141161)
    checks,threshold_checks=0,0
    for m,q in ((9,56),(16,41)):
        group=[i for i,w in enumerate(weights(64,m)) for _ in range(w)]
        for e in (0,1,5,12,12,12,12):
            S=sorted(rng.sample(range(64),q))
            poly0=[rng.randrange(251) for _ in range(5)]
            true=[evalp(poly0,group[i]) for i in S]
            Y=true.copy()
            for j in rng.sample(range(q),e):
                Y[j]=(Y[j]+rng.randrange(1,251))%251
            by_group=[Counter() for _ in range(m)]
            for i,y in zip(S,Y):
                by_group[group[i]][y]+=1
            if m==16:
                mode_r=[(c.most_common(1)[0][0],max(0,2*c.most_common(1)[0][1]-sum(c.values()))) if c else (0,0)
                        for c in by_group]
                sizes=[]
                for r0 in range(1,5):
                    known=[(i,v) for i,(v,r) in enumerate(mode_r) if r>=r0]
                    sizes.append(2*sum(v!=evalp(poly0,i) for i,v in known)+(m-len(known)))
                assert min(sizes)<m-4 and sum(sizes)<=64-q+2*e
                threshold_checks+=1
            accepted=None
            for I in combinations([i for i,w in enumerate(by_group) if w],5):
                for cands in product(*(by_group[i] for i in I)):
                    p=lagrange(list(zip(I,cands)))
                    if sum(y!=evalp(p,group[i]) for i,y in zip(S,Y))<=12:
                        assert p==poly0
                        accepted=p
                        break
                if accepted is not None:
                    break
            assert accepted==poly0
            checks+=1
    print("grouped GF251 exact scalar controls:",checks,"reconstructions;",threshold_checks,"GMD threshold checks")

if __name__=="__main__":
    exact_cube_fibers()
    constructive_cover()
    fixture_costs()
    grouped_synthetic()
