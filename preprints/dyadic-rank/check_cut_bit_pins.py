"""Test the metered in-place pin scan. Run with python3 -B.

Use enough bits for the whole CRT product, b*t+1, for the literal
adder runs. Check the larger input-based allocation by arithmetic.
Generate one linked program per prime, with permuted input addresses.
"""
from collections import Counter
from math import factorial, prod

from check_cut_bit_rounds import odd_primes
from check_cut_bit_words import Meter, adc, bits, plus, power, times, value
from check_cut_uniform_square import Heap, Trace
from check_tiled import coefficients


class Bank:
    def __init__(self, n, k):
        self.k = k
        self.data = bytearray([1]) * (n * k)
        self.accesses = 0
        for i in range(n):
            self.store(i, 0)

    def store(self, i, x):
        k = self.k
        assert x.bit_length() <= k and (i + 1)*k <= len(self.data)
        self.data[i*k:(i + 1)*k] = bytes(bits(x, k))
        self.accesses += 1

    def load(self, i):
        self.accesses += 1
        return value(self.data[i*self.k:(i + 1)*self.k])


def formula(b, k, t, n):
    product = 4*(b+1)*b
    common = 8*(b+1)*k + 2*b*product + 2*k*(b+1)
    site = 3*product + 4*(b+1)*k + 4*(b+1) + 2*k*b + k
    columns = t*(common + n*site) + n*k
    accesses = n + t*(1 + 4*n) + n
    return columns, accesses


def reverse(q, weights, coeff, tensor):
    # The scaled derivative of x^2+c*x is 2*x^2+c*x.
    mem = Heap()
    trace = Trace(mem, q, tensor)
    ids = list(range(len(weights)))
    if ids:
        split = q % len(ids)
        ids = ids[split:] + ids[:split]
    addr = {i: trace.leaf(weights[i]) for i in ids}
    out = trace.zero
    for i, x in addr.items():
        term = trace.gate(trace.mul(x, x), x, coeff[i] % q)
        out = trace.gate(out, term)
    trace.reverse(out)
    return mem, addr


def trial(vertices, p, M, n, tensor, stats):
    B = (vertices*M)**(p+2)
    t = (2*B).bit_length()
    limit = 8*(t+2)*((t+1).bit_length()+1)
    qs = odd_primes(limit, t)
    b = limit.bit_length()
    k = b*t+1
    assert 2*B < prod(qs) < 1 << k
    weights = [0 if i % 5 == 0 else (-1)**i for i in range(n)]
    targets = [0 if not x else (-B, B, -B//2, B//2)[i % 4]
               for i, x in enumerate(weights)]
    coeff = [z*x - 2*x for z, x in zip(targets, weights)]
    assert [2*x*x + c*x for x, c in zip(weights, coeff)] == targets

    bank, meter, m = Bank(n, k), Meter(k), 1

    def wide(x, y, width):
        assert y.bit_length() <= width and (x*y).bit_length() <= k
        v = bits(0, k)
        for j in reversed(range(width)):
            v, carry = adc(meter, k, v, v, 0)
            assert not carry
            v, carry = adc(meter, k, v, bits(x if (y >> j) & 1 else 0, k), 0)
            assert not carry
        assert value(v) == x*y
        return v

    for q in reversed(qs):
        mem, addr = reverse(q, weights, coeff, tensor)
        before = mem.reads
        one = bits(1, b+1)
        shift = times(meter, b, q, one, k, B)
        r = times(meter, b, q, one, k, m)
        inv = value(power(meter, b, q, r, b, q-2))
        assert m*inv % q == 1
        next_m = value(wide(m, q, b+1))
        for i in range(n):
            old = bank.load(i)
            v, g = mem[addr[i]], mem[addr[i]+1]
            y = times(meter, b, q, bits(v, b+1), b, g)
            assert value(y) == targets[i] % q
            reduced = times(meter, b, q, one, k, old)
            u = plus(meter, b, q, y, shift)
            neg = times(meter, b, q, reduced, b, q-1)
            diff = plus(meter, b, q, u, neg)
            d = value(times(meter, b, q, diff, b, inv))
            updated, carry = adc(meter, k, bits(old, k), wide(m, d, b), 0)
            assert not carry
            bank.store(i, value(updated))
            assert value(updated) == (B+targets[i]) % next_m
        assert mem.reads - before == 2*n
        m = next_m

    for i, z in enumerate(targets):
        x = bank.load(i)
        u, carry = adc(meter, k, bits(x, k), bits((1 << k)-1-B, k), 1)
        assert value(u) + (carry-1)*(1 << k) == z

    measured = meter.visits, bank.accesses + t*(1+2*n)
    assert measured == formula(b, k, t, n)
    L = 2 + (vertices+1).bit_length() + M.bit_length()
    F = 64 + 4*p + factorial(p).bit_length()
    A = 16*F*L
    assert b+1 <= A and t <= A and k <= A*A
    charge = sum(formula(b, A*A, t, n))
    assert charge <= 32*(n+1)*A**4
    assert 32*(n+1)*A**4 <= 32*(p+2)*(16*F)**4*(vertices+1)*L**(p+3)
    stats.update(cases=1, primes=t, sites=n, updates=n*t, columns=meter.visits,
                 accesses=measured[1], negative=sum(z < 0 for z in targets))


def check():
    tensor, stats = coefficients(), Counter()
    for v, p, M in ((0, 3, 1), (1, 3, 0), (1, 1, 1), (2, 3, 1),
                    (3, 3, 2), (5, 1, 2), (3, 4, 1)):
        for n in sorted({0, min(1, (p+2)*v), (p+2)*v}):
            trial(v, p, M, n, tensor, stats)
    print('bit_pins', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
