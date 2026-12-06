from itertools import product
from random import Random
from collections import Counter
from pasch import brute, count_algebraic_control
r=Random(187311)
t=Counter()
for i in range(40):
    tables=[{x:r.randint(-5,5) for x in product(range(3),repeat=3) if r.randrange(4)<3}
            for j in range(4)]
    ans=brute(tables)
    for c in [(1,1,1),(2,1,1),(4,2,3),(25,25,25)]:
        assert count_algebraic_control(tables,c,t)==ans
assert all(t[x]>0 for x in ('dense paired port','small middle','dense middle','small queried fiber')),t
print('PASS 160 algebraic-control layouts (direct exact scalar dense engine);', dict(t))
