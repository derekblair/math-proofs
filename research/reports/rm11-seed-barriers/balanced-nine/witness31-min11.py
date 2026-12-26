#!/usr/bin/env python3
"""Independent sharpness check for the unsigned 31-point bound."""
from collections import Counter
P=[7,33,38,58,62,71,81,82,87,98,113,129,132,137,139,158,163,177,179,186,191,193,195,201,204,205,208,216,225,229,251]
assert len(P)==len(set(P))==31 and all(0<=x<256 for x in P)
W=[sum((x&y).bit_count()%2 for x in P) for y in range(1,256)]
assert all(11<=w<=20 for w in W)
assert min(min(w,31-w) for w in W)==11
print('terminal nonzero directions',len(W),'cut',min(min(w,31-w) for w in W),'histogram',sorted(Counter(min(w,31-w) for w in W).items()))
