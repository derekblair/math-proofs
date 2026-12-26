from itertools import product
from collections import Counter

P={12,-4,-20,-36}
def chi(x,y):
    return 1-2*((x&y).bit_count()%2)

shapes=Counter()
for h in range(1,32):
    if h.bit_count()<2:
        continue
    for s in (-1,1):
        a=[(-(6-2*x.bit_count()+s*chi(x,h))+130)%3-1 for x in range(32)]
        w=4*sum(t!=0 for t in a)
        if w not in (68,92):
            continue
        B=[sum(t*chi(x,y) for x,t in enumerate(a)) for y in range(32)]
        allowed=lambda b:[n for n in range(0,15,2) if (-1)**(1+n//2)*(8*b-6*(14-2*n)) in P]
        if not all(allowed(b) for b in B):
            continue
        peakvalue=13 if w==68 else 15
        assert B.count(peakvalue)==1 and allowed(peakvalue)==[0]
        peak=B.index(peakvalue)
        low=[y for y,b in enumerate(B) if b in ({-5} if w==68 else {-5,-9})]
        assert len(low)==6 and all(min(allowed(B[y]))>=10 for y in low)
        assert all(sum(chi(x,y^peak)<0 for y in low)<=4 for x,t in enumerate(a) if t*chi(x,peak)==1)
        shapes[w]+=1
assert shapes=={68:6,92:20}
print(shapes)
