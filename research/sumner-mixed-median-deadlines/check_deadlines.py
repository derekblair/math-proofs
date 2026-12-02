"""Independent finite controls of the unsorted physical rank arithmetic."""
from itertools import product

rows=0
for k in range(1,8):
    for p in product(*(range(1,2*i+2) for i in range(k))):
        if len(set(p))!=k:
            continue
        rows+=1
        for i,x in enumerate(p):
            # Right half: middle index 2*a-1 + x, with x>=1.
            assert sum(y>x for y in p) <= k-1-x//2
            # Left half: middle index 2*a-1 - x.
            ell=2*k-1-x
            assert sum(y>x for y in p) <= (ell+1)//2
            # Crossing deficits obtained directly from the physical deadline.
            assert ell//2 >= k-1-i
            for a in (1,2,7):
                rr=2*a-1+x
                assert rr//2 <= a+i
print("Exact distinct deadline assignments:",rows)
