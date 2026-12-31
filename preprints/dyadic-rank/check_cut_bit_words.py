"""Bit-time model for one word operation. Run with python3 -B.

The four word routines of lean/MathProofs/DyadicRank/Bits.lean run on
bit arrays behind an access meter: ripple addition with a conditional
subtraction, schoolbook multiplication, restoring division and powering.
Each adder column is one visit: three input bits and two output bits,
each charged with its address, and one loop index of the working width.
Reading an indexed bit, shifting a word and selecting a conditional
operand move one transfer per bit. Compare every value with modular
arithmetic, every column count with the Lean formulas, every measured
access count with the charged cost and the charged costs with the
lambda bounds of StoredBitWords and StoredBitTotal.
"""
from collections import Counter
from math import gcd
from random import Random

from check_rank_scale import fifth

PRIMES = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
          71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]


def transfer(A):
    return 1 + A


def column(A, w):
    return 5 * transfer(A) + (w + 1)


def shifts(A, w):
    return 7 * w * (w + 1) * transfer(A)


def select(A, w):
    return 2 * (w + 1) * transfer(A)


def add_columns(w):
    return 2 * (w + 1)


def mul_columns(w):
    return 4 * w * (w + 1)


def div_columns(w):
    return w * (w + 1)


def inv_columns(w):
    return 2 * w * mul_columns(w)


def add_cost(A, w):
    return add_columns(w) * column(A, w) + select(A, w)


def mul_cost(A, w):
    return mul_columns(w) * column(A, w) + shifts(A, w)


def div_cost(A, w):
    return div_columns(w) * column(A, w) + shifts(A, w)


def inv_cost(A, w):
    return 2 * w * mul_cost(A, w) + w * shifts(A, w)


class Meter:
    def __init__(self, A):
        self.A, self.visits, self.moved, self.index = A, 0, 0, 0

    def read(self):
        self.moved += transfer(self.A)

    def write(self):
        self.moved += transfer(self.A)

    def swap(self, n):
        """Read and write n bits: a shift or a conditional operand."""
        self.moved += 2 * n * transfer(self.A)

    def visit(self, w):
        self.visits += 1
        self.moved += 5 * transfer(self.A)
        self.index += w

    @property
    def total(self):
        return self.moved + self.index


def bits(x, w):
    return [(x >> i) & 1 for i in range(w)]


def value(bs):
    return sum(b << i for i, b in enumerate(bs))


def adc(m, w, x, y, c):
    out, carry = [], c
    for i in range(w):
        d = x[i] + y[i] + carry
        out.append(d & 1)
        carry = d >> 1
        m.visit(w)
    return out, carry


def plus(m, w, p, x, y):
    """Modular sum of two residues held in w+1 bits."""
    comp = bits((1 << (w + 1)) - p, w + 1)
    s, _ = adc(m, w + 1, x, y, 0)
    t, carry = adc(m, w + 1, s, comp, 0)
    m.swap(w + 1)
    return t if carry else s


def times(m, w, p, x, k, y):
    if k == 0:
        return [0] * (w + 1)
    m.read()
    a = times(m, w, p, x, k - 1, y >> 1)
    d = plus(m, w, p, a, a)
    m.swap(w + 1)
    return plus(m, w, p, d, x if y & 1 else [0] * (w + 1))


def divide(m, w, d, k, x):
    """Restoring division of a k-bit dividend by d at most 2^w.

    The quotient is shifted left and its new bit appended at each level,
    as in the Lean routine."""
    if k == 0:
        return 0, [0] * (w + 1)
    q, rest = divide(m, w, d, k - 1, x >> 1)
    m.read()
    m.swap(w + 1)
    r = [x & 1] + rest[:w]
    comp = bits((1 << (w + 1)) - d, w + 1)
    t, carry = adc(m, w + 1, r, comp, 0)
    m.swap(w + 1)
    m.swap(w + 1)
    m.write()
    return (2 * q + 1, t) if carry else (2 * q, r)


def power(m, w, p, x, k, y):
    if k == 0:
        return [1] + [0] * w
    m.read()
    a = power(m, w, p, x, k - 1, y >> 1)
    c = times(m, w, p, a, w, value(a))
    m.swap(w + 1)
    operand = x if y & 1 else [1] + [0] * w
    return times(m, w, p, c, w, value(operand))


def check():
    rng, stats, ratio = Random(182590), Counter(), 0.0
    for w in range(1, 8):
        for p in PRIMES:
            if p > 1 << w:
                break
            xs = sorted({0, 1, p - 1, p // 2} | {rng.randrange(p) for _ in range(6)})
            for A in range(1, 4):
                for x in xs:
                    for y in xs:
                        m = Meter(A)
                        z = plus(m, w, p, bits(x, w + 1), bits(y, w + 1))
                        assert value(z) == (x + y) % p and m.visits == add_columns(w)
                        assert m.total <= add_cost(A, w)
                        ratio = max(ratio, m.total / add_cost(A, w))
                        m = Meter(A)
                        z = times(m, w, p, bits(x, w + 1), w, y)
                        assert value(z) == x * y % p and m.visits == mul_columns(w)
                        assert m.total <= mul_cost(A, w)
                        ratio = max(ratio, m.total / mul_cost(A, w))
                        stats.update(add=1, mul=1, columns=2 * m.visits)
                    if x:
                        m = Meter(A)
                        z = power(m, w, p, bits(x, w + 1), w, p - 2)
                        assert value(z) == pow(x, -1, p) and m.visits == inv_columns(w)
                        assert m.total <= inv_cost(A, w)
                        ratio = max(ratio, m.total / inv_cost(A, w))
                        stats.update(inverse=1, columns=m.visits)
                for d in range(1, 1 << w + 1):
                    if gcd(d, 1 << w) == 1 or d in (1, 2) or rng.randrange(8) == 0:
                        for x in {0, 1, (1 << w) - 1, rng.randrange(1 << w)}:
                            m = Meter(A)
                            q, r = divide(m, w, d, w, x)
                            assert (q, value(r)) == divmod(x, d) and m.visits == div_columns(w)
                            assert m.total <= div_cost(A, w)
                            ratio = max(ratio, m.total / div_cost(A, w))
                            stats.update(div=1, columns=m.visits)
        for lam in range(1, 7):
            for A in range(0, lam + 1):
                if w > lam ** 2:
                    continue
                assert add_cost(A, w) <= 56 * lam ** 4
                assert mul_cost(A, w) <= 124 * lam ** 6
                assert div_cost(A, w) <= 52 * lam ** 6
                assert inv_cost(A, w) <= 276 * lam ** 7
                assert add_cost(A, w) + mul_cost(A, w) + div_cost(A, w) + inv_cost(A, w) <= 600 * lam ** 7
                stats.update(bounds=1)
    # The exact tile allowance of Section 584 is the ceiling of
    # 4 * 4^(14/5) * 10002, that is of ((4*10002)^5 * 2^28)^(1/5).
    x = 40008 ** 5 * 2 ** 28
    root = fifth(x)
    grid = root + int(root ** 5 != x)
    assert grid == 1940506 and grid <= 4 * 64 * 10002
    stats.update(grid=grid, ratio=int(ratio * 1000))
    print('bit_words', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
