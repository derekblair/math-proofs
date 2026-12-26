"""Verify the four-flip t=8 screen over the hyperbolic active six-space."""
from itertools import combinations

def chi(a,x):
    return 1-2*((a&x).bit_count()%2)

def sig(a):
    return 1-2*(sum((a&m)==m for m in (3,12,48))%2)

# Frequency translation of the root support to contain zero is a
# spatial modulation of its signed Fourier transform. Its effect on
# the quadratic sign is affine. We allow every relative sign below,
# and for the mean-cap test include both overall signs.
X = [[chi(x,a) for a in range(64)] for x in range(64)]
S = [sig(a) for a in range(64)]
counts = [0,0]
for abc in combinations(range(1,64),3):
    for bits in range(8):
        W = tuple(2*(1+sum((1-2*((bits>>j)&1))*X[x][a]
                            for j,x in enumerate(abc))) for a in range(64))
        counts[0] += 1
        if sum(w%3 != 0 for w in W)>28:
            continue
        counts[1] += 1
        for sign in (-1,1):
            assert min(-8+sign*s*w for s,w in zip(S,W)) < -14
assert counts == [317688,2604], counts
print('Normalized four-flip roots:',counts)
