from itertools import combinations, product
def sub(t):
    return [x for r in range(len(t)+1) for x in combinations(t,r)]
def contains(iv,t):
    return iv[0] <= t <= iv[1]
def cover(iv,a,b):
    return contains(iv,a) and contains(iv,b)

ticks=range(-2,6)
checked=0
for L,a,b,R in combinations(ticks,4):
    iv=[(s,e) for s,e in combinations(ticks,2) if cover((s,e),a,b)]
    for snaps in sub(tuple(x for x in ticks if x<L or x>R)):
        x=max((x for x in snaps if x<L), default=None)
        y=min((x for x in snaps if x>R), default=None)
        ext=[t for t in (x,y) if t is not None]
        for k in iv:
            assert any(contains(k,t) for t in snaps)==any(contains(k,t) for t in ext)
            checked+=1
        for k in iv:
            assert any(contains(k,t) for t in (L-1,R+1))==(k[0]<L or R<k[1])

# Enumerate every registry on all left endpoints, all right endpoints and
# one sentinel on each exterior. Classify schedules by literal boundary
# snapshots and availability rather than using the optimum formulas.
regchecks=0
for n in range(1,4):
    left=range(1,n+1); right=range(n+1,2*n+1)
    jobs=list(product(left,right))
    intervals=list(product(range(0,n+1),range(n+1,2*n+2)))
    opt={}
    for mask in range(1<<len(intervals)):
        m=mask.bit_count()
        h=0
        for a,b in jobs:
            active=[k for t,k in enumerate(intervals) if mask>>t&1 and cover(k,a,b)]
            if not active: break
            safe=[(not contains(k,a-1),not contains(k,b+1)) for k in active]
            if not all(any(k[i] for k in safe) for i in (0,1)): break
            h+=any(all(k) for k in safe)
        else:
            opt[m]=max(h,opt.get(m,0))
        regchecks+=1
    assert min(opt)==2*n-1
    assert all(h==min(m,n*n) for m,h in opt.items())

assert (1024-63)*1184==1137824
assert (1024-63)*2400==2306400
assert (1985-1024)*1088==1045568
assert 1024*3309==3388416
print(checked,"interval/exposure checks;",regchecks,"enumerated registries; byte arithmetic checked")
