from fractions import Fraction as F
from itertools import product
from math import prod
p=F(3,4); t=1
l=sorted((prod(x)/2**t for x in product((p,1-p),repeat=2)),reverse=True)
a=F(23,96)
assert l==[F(9,32),F(3,32),F(3,32),F(1,32)]
q=[max(x,a) for x in l]
assert q==[F(9,32),a,a,a] and sum(q)==1 and max(q)>F(1,4)
print('exact spectral relaxation fixture passed')
