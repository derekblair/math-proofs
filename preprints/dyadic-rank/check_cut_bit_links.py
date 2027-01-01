"""Check the linked reverse loop against forward tangent vectors.

Run with python3 -B. Use the six physical words in Trace.gate.
Vary the unrelated arrays between gates and seed earlier results too.
Check the address formulas with integers, without allocating the reserve.
"""
from collections import Counter
from math import factorial
from random import Random

from check_cut_uniform_square import Heap, Trace
from check_tiled import coefficients


def sizing(n, e, M, p, stats):
    L = 2 + (n+e+1).bit_length() + M.bit_length()
    h = max(0, n-1).bit_length()
    H = h+2
    t = (2*(n*M)**(p+2)).bit_length()
    N = 8*(t+2)*((t+1).bit_length()+1)
    b = N.bit_length()
    u = (64 + 4*p + factorial(p).bit_length())*L
    A, W = 16*u, (16*u)**2
    assert H <= L and t <= (p+4)*L and N <= 8*(t+2)**2
    assert b <= 2*t+8 and b+3 <= u and b*t+1 <= W
    search = 2*(2*(N+1)).bit_length()*((N-1).bit_length()+2)*N
    screen = (N+1)*2*((N-1).bit_length()+1)
    assert search+screen <= 68*u**4
    prefix = 3*n+2*e+2

    def ledger(r):
        Q = e*r+(n+1)*r**p
        return 2308 + 2*(p+2)*n + factorial(p)*Q*10**7*(p+1)*H**(p+2)

    cells = prefix + ledger(n+1)
    assert cells.bit_length() <= u
    assert max(cells*W, n*n).bit_length() <= A
    for r in {1, max(1, n//2), max(1, n)}:
        assert prefix + ledger(r) <= cells
    stats.update(shapes=1, empty=n == 0, over64=(cells*W).bit_length() > 64)


def run(q, size, count, seed, rng, tensor, stats):
    m = Heap()
    tr = Trace(m, q, tensor)
    # Zero inputs and shared parents exercise the multiplicative rule.
    values = [0] + [rng.randrange(q) for _ in range(size-1)]
    leaves = [tr.leaf(x) for x in values]
    tangents = {i: [int(i == j) for j in leaves] for i in leaves}
    base, last, gaps, mul = m.top, 0, 0, 0
    before = m.reads + m.writes
    addresses = leaves[:]
    for step in range(count):
        x = rng.choice(addresses)
        y = x if step % 3 == 0 else rng.choice(addresses)
        c = q if step % 2 == 0 else rng.randrange(q)
        gap = rng.randrange(9)
        m.reserve(gap, 97)
        gaps += gap
        j = tr.gate(x, y, c)
        assert j == base + gaps + 6*step + 4
        assert list(m.a[j-4:j]) == [last, x, y, c]
        assert m.a[j+1] == 0
        a, b = m.a[x], m.a[y]
        assert m.a[j] == (a*b if c == q else a+c*b) % q
        tangents[j] = [((u*b + a*v) if c == q else (u + c*v)) % q
                       for u, v in zip(tangents[x], tangents[y])]
        addresses.append(j)
        mul += c == q
        last = j
        stats.update(aliases=x == y)
    assert m.top == base + gaps + 6*count
    assert m.reads + m.writes - before == gaps + 8*count
    out = addresses[seed]
    tr.reverse(out)
    assert [m.a[i+1] for i in leaves] == tangents[out]
    traffic = m.reads + m.writes - before - gaps
    assert traffic == 8*count + 1 + 9*count + 2*mul <= 1 + 4*m.top
    stats.update(runs=1, inputs=size, records=count, products=mul, gap_words=gaps,
                 traffic=traffic, old_seed=out != last)


def check():
    rng, stats, tensor = Random(182113), Counter(), coefficients()
    for n in (0, 1, 2, 3, 7, 8, 9, 255, 256, 257, 2**64, 2**127+1):
        for e in (0, n, n*n, 2*n*n+1):
            for M in (1, 2, 2**63-1, 2**64):
                for p in (1, 3, 4, 8, 17):
                    sizing(n, e, M, p, stats)
    for q in (3, 5, 17, 127):
        for size in range(1, 9):
            for count in (0, 1, 2, 7, 32, 101):
                for seed in (0, -1, (size+count)//2):
                    run(q, size, count, seed, rng, tensor, stats)
    print('bit_links', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
