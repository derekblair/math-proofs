from fractions import Fraction as F
from itertools import product

# Lower area bounds; quadratic radicals are bounded without floating point.
assert (F(1299,500)*2/3)**2 < 3
assert ((F(1207,250)-2)/2)**2 < 2
# (769/250)^2 < 5+2 sqrt(5).
assert ((F(769,250)**2-5)/2)**2 < 5
assert (F(1119,100)/3-2)**2 < 3
u=F(121,2401)
assert u<F(14,247) and (1-u/7)/(1-u/2)<F(49,48)
assert F(1,6)-u/120>F(1,7)
# Exact scaled polygon lower areas (units 1/1000); budget uses pi lower bound.
lo=[1000,2598,4828,7690,11190]
for b,want in [(4,2),(6,4),(8,9)]:
    upper=F(3*b*b*1000*10000,4*31415)
    best=-1
    for row in product(range(3),*[range(16)]*4):
        if sum(x*a for x,a in zip(row,lo))<upper:
            I=sum(x*(i+1) for i,x in enumerate(row))+1-b//2
            best=max(best,I)
    assert best==want,(b,best,want)
    print("short disk",b,"interior bound",best)
assert max((3*q+t)//2 for q in range(3) for t in range(4-q))==3
assert F(3*461*461,10000)<64
for g in range(2,30):
    for q in range(3):
        for t in range(4-q):
            m=(12*(g-1)+2*q-2*t)//4
            assert 2*(q+t+m)+4*(g-1)<=10*(g-1)+6
    assert 63*(10*(g-1)+6)==630*(g-1)+378
print("maximum genus-two cap order",630+378,"; no graph enumeration")
