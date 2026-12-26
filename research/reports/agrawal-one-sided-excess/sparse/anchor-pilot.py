#!/usr/bin/env python3
"""Exact endpoint-and-curvature pilot for the signed binomial KL moment at x=1/8."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
import sys

SCALE = 1 << 40
SCALE8 = SCALE**8
TARGET = Q(1, 16)
START = Q(1, 64)
TILT_COMPLEMENT = Q(7, 8)

def floor_eighth_root(n):
    if n <= 1:
        return n
    x = 1 << ((n.bit_length() + 7) // 8)
    while True:
        y = (7*x + n//x**7)//8
        if y >= x:
            assert x**8 <= n < (x+1)**8
            return x
        x = y

@lru_cache(maxsize=None)
def endpoint(n, q):
    p = q/n
    out = []
    for k in range(n+1):
        z = Q(k,n)
        w = comb(n,k)*p**k*(1-p)**(n-k)
        m = comb(n,k)*z**k*(1-z)**(n-k)
        y = m*w**7
        U = floor_eighth_root((y.numerator*SCALE8)//y.denominator)
        if U**8*y.denominator < y.numerator*SCALE8:
            U += 1
        assert U**8*y.denominator >= y.numerator*SCALE8
        out.append((U, U - (w.numerator*SCALE)//w.denominator))
    return tuple(out)

def certify(n, lo, hi, cells, depth=0):
    assert ZERO < lo < hi <= Q(n,2)
    assert not any(lo < k < hi for k in range(1,n+1))
    eps = hi-lo
    mid = (lo+hi)/2
    corners = (endpoint(n,lo),endpoint(n,hi))
    caps = []
    for high in (False,True):
        K = [k for k in range(n+1) if (k>mid if high else k<mid)]
        G = {k: max(row[k][0] for row in corners) for k in K}
        U0 = Q(sum(G.values()),SCALE)
        U1 = Q(sum(k*G[k] for k in K),SCALE)
        C = TILT_COMPLEMENT*(U1/lo**2+4*U0/n)+2/lo
        bound = max(Q(sum(row[k][1] for k in K),SCALE) for row in corners)+C*eps**2/8
        caps.append(bound)
    if max(caps) <= TARGET:
        cells.append((n,lo,hi,*caps,depth))
        return
    assert depth < 20, (n,lo,hi,caps)
    certify(n,lo,mid,cells,depth+1)
    certify(n,mid,hi,cells,depth+1)

ZERO = Q(0)
N = int(sys.argv[1]) if len(sys.argv)>1 else 12
assert 1 <= N <= 128
total = 0
worst = (Q(0),None)
for n in range(1,N+1):
    cuts = [START]+[Q(k) for k in range(1,(n+1)//2)]+[Q(n,2)]
    cells = []
    for lo,hi in zip(cuts,cuts[1:]):
        certify(n,lo,hi,cells)
    assert cells[0][1] == START and cells[-1][2] == Q(n,2)
    assert all(cells[i][2] == cells[i+1][1] for i in range(len(cells)-1))
    total += len(cells)
    for c in cells:
        if max(c[3:5]) > worst[0]:
            worst = (max(c[3:5]),c[:3])
    if len(sys.argv)>2 and sys.argv[2]=="--emit":
        for c in cells: print("\t".join(map(str,c)))
    endpoint.cache_clear()
print(f"n=1..{N}; cells={total}; signed_checks={2*total}; all pass")
print(f"max exact bound={worst[0]}; cell={worst[1]}")
