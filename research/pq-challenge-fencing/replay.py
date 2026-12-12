"""Exhaustive finite controls on abstract quorum/timer arithmetic."""
from itertools import combinations, product
from fractions import Fraction as Q
count=0
for n in range(1,8):
    masks={k:[sum(1<<i for i in a) for a in combinations(range(n),k)]
           for k in range(1,n+1)}
    for f,u,r in product(range(n),range(1,n+1),range(1,n+1)):
        least=min((x&y).bit_count() for x,y in product(masks[u],masks[r]))
        assert least==max(0,u+r-n)
        assert (least>f)==(u+r>=n+f+1)
        count+=1
print("exhaustive quorum-size controls:",count)

# No accepted after-retirement use crosses claimed bound; grid runs also
# verify extrema by approaching t_R from below with fast witnesses/slow sink.
count=0; witnesses=0
for sw,sg,L,g in product(range(3),range(3),range(1,6),range(3)):
    H=max(0,L+sw+sg-g)
    for rev,s,e_w,e_g,t in product(range(3),range(-2,3),range(-sw,sw+1),
                                     range(-sg,sg+1),range(14)):
        if s>rev or t<rev: continue
        if t+e_g+g<s+e_w+L:
            assert t-rev < H
        count+=1
    if H>0:
        eps=Q(1,10); rev=0; s=-eps; t=H-2*eps
        assert t>=0 and t-sg+g<s+sw+L
        witnesses+=1
print("absolute-time controls / tight schedules:",count,witnesses)

count=0
for rho,tau in product((Q(0),Q(1,10),Q(1,4),Q(1,2)),range(1,5)):
    H=tau/(1-rho)
    for rate in (1-rho,1,1+rho):
        for mint,t in product((Q(-i,10) for i in range(10)), (Q(i,10) for i in range(100))):
            if rate*(t-mint)<tau:
                assert t<H
            count+=1
    assert (1-rho)*(H-Q(1,100)+Q(1,200))<tau
print("relative-time drift controls:",count)
assert 100*(1+Q(1,1000))/(1-Q(1,1000))==Q(100100,999)
print("reference example: exact")
