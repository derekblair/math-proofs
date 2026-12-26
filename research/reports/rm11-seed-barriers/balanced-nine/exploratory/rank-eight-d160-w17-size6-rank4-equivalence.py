#!/usr/bin/env python3
"""Check transport from the extra-7 rank-four projection shelf to extra-3."""
import sys
assert len(sys.argv)==3
shelf3, shelf7 = ({tuple(map(int,l.split())) for l in open(p)} for p in sys.argv[1:])
chi=lambda x,y: 1-2*((x&y).bit_count()%2)
t,L=1,[3,5,1,9]
assert {t^x for x in [0,*L,L[0]^L[1]]}=={0,1,2,4,8,7}
D=[sum((chi(x,u)<0)<<j for j,u in enumerate(L)) for x in range(16)]
assert len(set(D))==16
def a(extra,x):return (5-2*x.bit_count()+chi(x,extra)+130)%3-1
assert all(a(7,x)==chi(t,x)*a(3,D[x]) for x in range(16))
support=lambda extra:[x for x in range(16) if a(extra,x)]
def transport(row):
    p,y,sign,*ns=row
    vals={D[x]:v for x,v in zip(support(7),ns)}
    return (p,D[y] if p else 0,sign*chi(t,y) if p else -1,*[vals[x] for x in support(3)])
assert len(shelf3)==len(shelf7)==242 and {transport(row) for row in shelf7}==shelf3
print("242 exact signed projection keys transported across both normalized shapes")
