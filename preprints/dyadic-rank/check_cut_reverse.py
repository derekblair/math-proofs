"""Full signed screen for the rank-one reverse arc. Run with python3 -B.

Enumerate ordered triples directly, with independent products omitting
one factor for each derivative. Rebuild the tape in every field. This
model checks values, derivatives, CRT prefixes and the final bit slice.
It does not measure the physical cost of the generator or field sweeps.
"""
from collections import Counter
from itertools import permutations
from math import comb
from random import Random

from check_archive import c
from check_cut_build import build
from check_cut_chain import accepts
from check_cut_guard import guard
from check_cut_odd import screen, write
from check_cut_schedule import coefficient


def oracle(raw, weights):
    n = len(raw)
    u, v, a, b, c0 = weights
    g = [[0]*n for _ in weights]
    total = count = 0
    for x, row in enumerate(raw):
        for y in range(n):
            if x == y:
                continue
            mid = [i for i in row if y in raw[i]]
            uv = u[x]*v[y]
            for i, j, k in permutations(mid, 3):
                count += 1
                t = a[i]*b[j]*c0[k]
                total += uv*t
                g[0][x] += v[y]*t
                g[1][y] += u[x]*t
                g[2][i] += uv*b[j]*c0[k]
                g[3][j] += uv*a[i]*c0[k]
                g[4][k] += uv*a[i]*b[j]
    pins = [z*d for z, d in zip(sum(weights, []), sum(g, []), strict=True)]
    assert all(sum(pins[i:i+n]) == total for i in range(0, len(pins), n))
    assert count == 6*(comb(n, 5)+comb(n-3, 3))
    return count, total, sum(g, []), pins


def main():
    n, p, M = 42, 3, 1
    rng = Random(1829703)
    raw = [list(range(x+1, n)) for x in range(n)]
    raw[2].append(0)
    Q = sum(map(len, raw))+n+1
    stats = Counter()
    assert Q == 905 and not accepts(list(map(set, raw)))
    assert guard(raw, Q, stats)[1]
    assert guard([[i]+row for i, row in enumerate(raw)], Q, stats)[1]
    weights = [[rng.choice((-1, -1, 0, 1, 1)) for _ in raw] for _ in range(p+2)]
    count, total, grad, pins = oracle(raw, weights)
    inputs = sum(weights, [])
    assert min(pins) < 0 < max(pins) and total
    assert any(z == 0 and d for z, d in zip(inputs, grad, strict=True))
    radius = (n*M)**(p+2)
    qs, b, _ = screen(c(2*radius+1))
    limit = Q*coefficient(c(n), p, b)
    slots, modulus, lengths = [0]*len(inputs), 1, []
    for q in qs:
        tape, r = build(raw, tuple(range(n)), p, q, stats, True, b)
        lengths.append(len(tape.ops))
        assert r == 1 and lengths[-1] <= limit and max(tape.dst) < len(inputs)+limit
        value, partials = tape.run(inputs, q)
        assert value == total % q and partials == [z % q for z in grad]
        inverse = pow(modulus, -1, q)
        for i, (z, d) in enumerate(zip(inputs, partials, strict=True)):
            slots[i] += modulus*((z*d+radius-slots[i])*inverse % q)
        modulus *= q
        assert slots == [(pin+radius) % modulus for pin in pins]
    assert modulus > 2*radius and modulus < 2**(b*len(qs)+1)
    write(rng, 37, radius.bit_length(), [slot-radius for slot in slots], pins)
    print('Signed reverse arc', dict(n=n, p=p, weight_bound=M, injections=count, total=total,
          minimum=min(pins), maximum=max(pins), negative=sum(z < 0 for z in pins),
          zero_with_partial=sum(z == 0 and d != 0 for z, d in zip(inputs, grad, strict=True)),
          pins=len(pins), fields=len(qs), first=qs[0], last=qs[-1], width=b,
          gates=sum(lengths), maximum_length=max(lengths), limit=limit,
          derivatives=len(qs)*len(pins), prefixes=len(qs)*len(pins)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
