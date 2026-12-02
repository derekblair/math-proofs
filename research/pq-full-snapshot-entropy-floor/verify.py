from fractions import Fraction
from itertools import combinations
from math import comb, prod

def comp(n, k):
    if k == 1:
        yield (n,)
        return
    for z in range(n + 1):
        for rest in comp(n - z, k - 1):
            yield (z, *rest)

totals = []
for d in (2, 4, 8):
    b = d.bit_length() - 1
    size = 16
    u = size // d
    factors = [1] + [z ** (z * (d - 1)) for z in range(1, size + 1)]
    cases = ties = 0
    for z in comp(size, d):
        positives = sum(max(x - u, 0) for x in z)
        exp = (4 - b) * size * (d - 1) + b * positives * d
        upper = 1 << exp
        actual = prod(factors[x] for x in z)
        assert actual <= upper
        if actual == upper:
            ties += 1
            assert all(x == u for x in z) or max(z) == size
        cases += 1
    totals.append((cases, ties))
    print('Entropy grid:', d, cases, 'exact equality', ties)
assert totals == [(17, 3), (969, 5), (245157, 9)]

C = [x for x in reversed(range(1 << 12)) if x.bit_count() == 6][:512]
assert len(set(C)) == 512
compares = 0
for i, erased in enumerate(C):
    for j, target in enumerate(C):
        assert bool(target & ~erased) == (i != j)
        compares += i != j
assert compares == 261632
print('Distinct ordered support pairs:', compares)

for m in range(1, 11):
    for L in range(m + 1):
        flagsets = list(combinations(range(m), L))
        assert len(flagsets) == comb(m, L)
        for i in range(m):
            assert Fraction(sum(i in f for f in flagsets), len(flagsets)) == Fraction(L, m)
for L in range(513):
    pi = Fraction(comb(511, L - 1), comb(512, L)) if L else 0
    assert pi == Fraction(L, 512)
    tv = pi * (1 - Fraction(1, 2**256))
    assert 512 * 256 * (1 - tv / (1 - Fraction(1, 2**256))) == (512 - L) * 256
assert 512 * 256 // 8 == 16384
print('Tight fixed-width flag sizes tested:', 513)
print('Perfect-secrecy protected size:', 16384, 'bytes')
