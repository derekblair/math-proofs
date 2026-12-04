"""Exact arithmetic checks accompanying the two-site cut obstruction."""
from itertools import product

palette = (6, -2, -10, -18)
sign = lambda t: 1 if t % 8 == 6 else -1
options = lambda a: {t for t in range(-26, 27) if t % 4 == 2
                     and any(a == 3*t + sign(t)*b for b in palette)}
assert options(0) == {-6, -2, 2, 6}
assert options(64) == {18, 22}
proj = {(sign(a)*a + sign(b)*b)//2 for a,b in product(options(64),options(0))}
assert proj == {-10, -6, 10, 14}

for k in (20,22,24,26):
    for a,b in product(options(64), repeat=2):
        n, remainder = divmod(128*k-4*126-a*a-b*b,32)
        assert not remainder and 0 <= n <= 126
        moment = sign(a)*a+sign(b)*b+6*n-2*(126-n)
        assert moment == 16*(2*k-36)
        assert max(2*k-36, 36-k) < 18
assert 2*20-36 < min(map(abs,proj))
rows = [(w,k,p,w-k-p,64-w+3*p)
        for w in (24,27) for k in (22,24,26)
        for p in range(2,w-k+1) if w-k-p >= 2 and (w-k-p)%2 == 0]
assert rows == [(27,22,3,2,46)]

for rank in (4,6):
    q = [sum(((x>>i)&1)*((x>>(i+1))&1) for i in range(0,rank,2))%2
         for x in range(64)]
    for lin,c in product(range(64),(0,1)):
        zero = sum((q[x]+(x&lin).bit_count()+c)%2==0 for x in range(64))
        assert zero <= 40
print('Exact checks passed: signed palette, projections, moment, only distance-156 opposite row, rank >=4 bound.')
