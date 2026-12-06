from itertools import combinations, product
from random import Random
def mask(xs):
    return sum(1<<(127-x) for x in xs)
checks=0
for k in range(9):
    candidates=[(x, mask(x)) for x in combinations(range(8),k)]
    for (a,A),(b,B) in product(candidates,repeat=2):
        assert (a<b)==(A>B)
        checks+=1
rng=Random(119846)
for _ in range(20000):
    k=rng.randrange(13)
    a=tuple(sorted(rng.sample(range(128),k)))
    b=tuple(sorted(rng.sample(range(128),k)))
    assert (a<b)==(mask(a)>mask(b))
    checks+=1
print("terminal exact pair comparisons",checks)
