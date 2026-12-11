from itertools import combinations_with_replacement, product
from math import comb
def sizes(b):
    return [v for v in combinations_with_replacement(range(2,16),b) if sum(v)==15]
def pairs(v): return sum(comb(k,2) for k in v)
assert sizes(7)==[(2,2,2,2,2,2,3)] and pairs(sizes(7)[0])==9
assert [v for v in sizes(6) if pairs(v)>=15]==[(2,2,2,2,2,5)]
assert pairs((2,2,2,2,2,5))==15
assert {s for s in (-1,1) if (2*s+1)%3==0}=={1}
for signs in product((-1,1),repeat=4):
    assert any(sum(s*(-1)**((x&p).bit_count()%2)
                   for p,s in zip((0,1,2,4),signs))%3==0 for x in range(8))
assert 16*25>15**2
print("Block sizes, required pair sign and four-point controls passed.")
