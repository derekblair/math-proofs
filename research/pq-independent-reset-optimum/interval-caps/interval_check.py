from itertools import product
from random import Random
from fractions import Fraction

def profiles(n,E,caps):
    return [xs for xs in product(range(n+1),repeat=E)
            if all(sum(xs[a:b])<=B for a,b,B in caps)]

def distances(n,e,caps):
    # Coordinate j means j newest epochs, and all prospective future counts are zero.
    edges=[(i,i+1,n) for i in range(e)]+[(i+1,i,0) for i in range(e)]
    edges += [(e-min(b,e),e-a,B) for a,b,B in caps if a<e]
    d=[0]+[n*e+1]*e
    for _ in range(e+1):
        for a,b,w in edges:
            d[b]=min(d[b],d[a]+w)
    return d

def bellman(n,E,q,caps):
    B=[0]
    for e in range(1,E+1):
        d=distances(n,e,caps)
        v=0 if d[e]<=q else min((B[e-h]+n-q+d[h] for h in range(1,e) if d[h]<=q),
                               default=float("inf"))
        B.append(v)
    return B[-1]

def capture_sequences(n,E,caps):
    return [ms for ms in product(range(1<<n),repeat=E)
            if all(sum(x.bit_count() for x in ms[a:b])<=B for a,b,B in caps)]

def controls():
    rng=Random(919)
    count=0
    for n,E,num in ((2,4,8),(3,3,14),(4,2,8)):
        possible=[(i,j) for i in range(E) for j in range(i+1,E+1)]
        for trial in range(num):
            caps=[(i,j,rng.randrange(n*(j-i)+1)) for i,j in possible if rng.randrange(3)]
            if trial==0: caps=[(0,E,n*(E-1))]
            if trial==1: caps=[(0,E,n)]
            ps=profiles(n,E,caps)
            for e in range(1,E+1):
                ds=distances(n,e,caps)
                assert ds==[max(sum(x[e-h:e]) for x in ps) for h in range(e+1)]
                counts=tuple(ds[h]-ds[h-1] for h in reversed(range(1,e+1)))+(0,)*(E-e)
                assert counts in ps
            cs=capture_sequences(n,E,caps)
            best=[float("inf")]*n
            for rs in product(range(1<<n),repeat=E):
                worst=0
                for c in cs:
                    s=0
                    for r,a in zip(rs,c):
                        s=(s&~r)|a
                        worst=max(worst,s.bit_count())
                k=sum(r.bit_count() for r in rs)
                for q in range(worst,n): best[q]=min(best[q],k)
                count+=1
            assert best==[bellman(n,E,q,caps) for q in range(n)],(n,E,caps,best)
    return count

def rolling_controls():
    count=0
    for E,w,f in product(range(1,7),range(1,5),range(1,4)):
        for B in range(f*w+1):
            caps=[(i,j,B) for i in range(E) for j in range(i+1,min(E,i+w)+1)]
            caps += [(i,i+1,f) for i in range(E)]
            brute=max(map(sum,profiles(f,E,caps)))
            pred=B*(E//w)+min(B,f*(E%w))
            assert brute==pred
            count+=1
    beta=lambda h:5*(h//3)+min(5,4*(h%3))
    candidates=[(Fraction(25+beta(h),h),h) for h in range(1,51) if beta(h)<=39]
    assert min(candidates)==(Fraction(20,7),21)
    # Noninterval upper constraints on reversed counts: x[0]+x[1]≤1, x[0]+x[2]≤1.
    p=[x for x in product(range(2),repeat=3) if x[0]+x[1]<=1 and x[0]+x[2]<=1]
    assert [max(sum(x[:h]) for x in p) for h in [1,2,3]]==[1,1,2]
    assert not any(x[0] and sum(x)>=2 for x in p)
    return count

if __name__=="__main__":
    print("exhaustive reset schedules under arbitrary overlapping interval caps:",controls())
    print("independent closed rolling-window rank controls:",rolling_controls())
    print("PASS interval optimum, rolling rate and noninterval negative control")
