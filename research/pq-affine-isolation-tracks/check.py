from itertools import product,combinations,combinations_with_replacement
from collections import Counter

def gf8(x,y):
    z=0
    for _ in range(3):
        if y&1:z^=x
        y>>=1
        x<<=1
        if x&8:x^=0b1011
    return z

def validate_affine():
    assert all(gf8(a,a)==0 if a==0 else any(gf8(a,b)==1 for b in range(1,8)) for a in range(8))
    P=list(product(range(8),repeat=2))
    C=[tuple([x]+[y^gf8(a,x) for a in range(8)]) for x,y in P]
    assert len(set(C))==64
    assert all(sum(x==y for x,y in zip(a,b))==1 for a,b in combinations(C,2))
    for j in range(9):
        assert Counter(v[j] for v in C)==Counter({i:8 for i in range(8)})
    ct=0
    for t in range(64):
        masks={j:sum(1<<i for i in range(4) if C[t][i]==C[j][i])
               for j in range(64) if j!=t}
        for b in range(1,4):
            for F in combinations(masks,b):
                hit=0
                for j in F:hit|=masks[j]
                assert hit&((1<<(b+1))-1)!=(1<<(b+1))-1
                ct+=1
    return ct

def partitions(n):
    def gen(xs):
        if len(xs)==n:
            yield tuple(xs)
        else:
            for c in range(max(xs)+2):
                yield from gen(xs+[c])
    return list(gen([0]))

def verify_tiny_counts():
    P=partitions(4)
    ct=0
    for r in (2,3):
        best=100
        for ts in combinations_with_replacement(P,r):
            N=[ [{j for j in range(4) if i!=j and row[i]==row[j]}
                 for row in ts] for i in range(4)]
            direct=all(any(not (set(F)&V) for V in N[i]) for i in range(4)
                       for F in combinations([j for j in range(4) if j!=i],r-1))
            crit=all(any(not V for V in Ns) or
                     all(not (V&W) for V,W in combinations(Ns,2)) for Ns in N)
            assert direct==crit
            if direct: best=min(best,sum(len(set(row)) for row in ts))
            ct+=1
        assert best==r*2
    return ct

def exact_adaptive():
    # Pure table abstraction. Target 0; tracks are rows and columns of a 2x2.
    # Worst-case leakage outputs its seed component in each intersected track.
    # The exposure identity can depend on the already-returned Test bit.
    cohorts={1:(0,),2:(1,),3:()}
    ct=0
    for before in (False,True):
        for i0,i1 in product(cohorts,repeat=2):
            hs=[Counter(),Counter()]
            for b,s0,s1,r in product(range(2),repeat=4):
                test=s0^s1 if b else r
                who=i0 if before else (i0,i1)[test]
                js=cohorts[who]
                leak=tuple((s0,s1)[j] for j in js)
                sel=next(j for j in (0,1) if j not in js)
                hs[b][(test,who,leak,sel)]+=1
            assert hs[0]==hs[1]
            ct+=1
    return ct

def wire():
    n,Q=64,8
    cost=lambda s,r:r*(n*(320*(3-s)+128)+Q*320*s)
    assert [cost(3,r) for r in range(2,5)]==[31744,47616,63488]
    assert cost(2,2)==67584 and n*1088==69632
    assert 3+Q==11 and 2+2*Q==18
    assert [n*1088-cost(3,r) for r in range(2,5)]==[37888,22016,6144]
    assert n*1088-cost(2,2)==2048

if __name__=="__main__":
    print("64-receiver explicit exposure witnesses for b ≤ 3:",validate_affine())
    print("all fixed-minimal-track 4-receiver partition tuples, singleton-inclusive:",verify_tiny_counts())
    print("exact adaptive branch/selector toy controls:",exact_adaptive())
    wire()
    print("PASS partition wire and independent exposure arithmetic")
