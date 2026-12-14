"""Independent exact control: enumerate period spaces and both quotient matrices."""
from itertools import product


def q(x):
    w = x.bit_count()
    return ((w * (w - 1)) // 2) & 1


def pairing(a, b):
    return q(a ^ b) ^ q(a) ^ q(b)


spaces = {frozenset([0])}
for rank in range(4):
    spaces = {
        t | frozenset(x ^ v for x in t)
        for t in spaces
        for v in range(1, 256)
        if v not in t and not q(v) and all(not pairing(x, v) for x in t)
    }
assert all(len(t) == 16 and all(not q(x) for x in t) for t in spaces)
even_spaces = [t for t in spaces if all(not (x.bit_count() & 1) for x in t)]
unit_spaces = [t for t in spaces if any(1 << i in t for i in range(8))]
assert len(even_spaces) + len(unit_spaces) == len(spaces)
assert all(len([i for i in range(8) if 1 << i in t]) == 1 for t in unit_spaces)


def sign(e):
    return 1 - 2 * (e & 1)


def mint_j(u, j):
    return (u % (1 << j)).bit_count()


def transport(x, v, d):
    return sign(sum(mint_j(v, j) for j in range(d) if (x >> j) & 1))


def matrix(d, basis):
    phases = {0: 1}
    for v in basis:
        phases.update({u ^ v: a * transport(u, v, d) for u, a in list(phases.items())})
    def rep(x):
        return min(x ^ v for v in phases)
    reps = sorted(set(map(rep, range(1 << d))))
    left = [x for x in reps if not x.bit_count() & 1]
    right = [x for x in reps if x.bit_count() & 1]
    assert len(left) == len(right) == 8
    def evaluate(x, y):
        for j in range(d):
            z = x ^ (1 << j)
            if rep(z) == y:
                return sign(mint_j(x, j)) * phases[y ^ z] * transport(y, y ^ z, d)
        return 0
    return [[evaluate(x, y) for y in left] for x in right]


def profiles(A):
    best = [-1] * 9
    for v in product((-1, 0, 1), repeat=8):
        k = v.count(0)
        score = k + sum(abs(sum(a*b for a, b in zip(row, v))) for row in A)
        best[k] = max(best[k], score)
    return best


print('maximal completely singular subspaces:', len(spaces),
      '; all-even:', len(even_spaces), '; unit-containing:', len(unit_spaces))
for d, basis, target in [(8, [15, 51, 85, 255], 20), (7, [15, 51, 85], 18)]:
    a = matrix(d, basis)
    for m in (a, list(zip(*a))):
        b = profiles(m)
        assert max(b) == target
        print('dimension', d, 'quotient maxima:', b)
