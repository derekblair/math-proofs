"""Literal simultaneous SL(2,F_q) label-orbit enumeration on simple blocks."""
from collections import deque

def count(poly, theta):
    bits = poly.bit_length() - 1
    q = 1 << bits
    def mul(a,b):
        z=0
        while b:
            if b & 1: z ^= a
            a <<= 1
            if a & q: a ^= poly
            b >>= 1
        return z
    # Upper/lower elementary shears on a binary basis generate all shears.
    basis = [1 << i for i in range(bits)]
    mul2 = [[mul(x,mul(t,t)) for x in range(q)] for t in basis]
    seen = set()
    n = 0
    for k in range(q**4):
        v = tuple((k >> (i*bits)) & (q-1) for i in range(4))
        if v in seen: continue
        n += 1
        seen.add(v)
        block = deque([v])
        while block:
            a,b,c,d = block.popleft()
            for t,m in zip(basis,mul2):
                z = (a, b^m[a]^t, c, d^m[c]^mul(theta,t))
                w = (a^m[b]^t, b, c^m[d]^mul(theta,t), d)
                for x in (z,w):
                    if x not in seen:
                        seen.add(x)
                        block.append(x)
    assert len(seen) == q**4 and n == 2*q+1
    print("SIMPLE",q,theta,n)
for p in (3,7,11,19):
    for theta in (0,1):
        count(p,theta)
