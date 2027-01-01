"""Grouped partitions and odd prime rounds. Run with python3 -B.

Compare the reversed restricted growth words with the cycle supports
of permutations, computing signs independently by inversion parity.
Use variable test charges for the nested sum. Check signed recovery
on weighted injections of the middle roles, without a graph compiler.
"""
from collections import Counter
from itertools import permutations
from math import factorial, isqrt, prod


def partitions(p):
    words = [()]
    for _ in range(p):
        words = [(i,) + w for w in words for i in range(max(w, default=-1) + 2)]
    return words


def blocks(word):
    groups = []
    for j, i in enumerate(reversed(word)):
        assert 0 <= i <= len(groups)
        if i == len(groups):
            groups.append([])
        groups[i].append(j)
    return tuple(map(tuple, groups))


def cycles(perm):
    seen, groups = set(), []
    for i in range(len(perm)):
        if i in seen:
            continue
        cycle = []
        while i not in seen:
            cycle.append(i)
            seen.add(i)
            i = perm[i]
        groups.append(tuple(sorted(cycle)))
    return tuple(groups)


def check_partitions(p, stats):
    words = partitions(p)
    groups = [blocks(w) for w in words]
    assert len(set(groups)) == len(words) == len(set(words)) <= factorial(p)
    assert all(len(w) == p for w in words)
    signed = Counter()
    for perm in permutations(range(p)):
        inversions = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        signed[cycles(perm)] += (-1) ** inversions
    assert set(groups) == set(signed)
    for part in groups:
        mu = prod((-1) ** (len(c)-1) * factorial(len(c)-1) for c in part)
        assert signed[part] == mu
    assert sum(map(abs, signed.values())) == factorial(p)
    stats.update(partitions=len(words), permutations=factorial(p))
    return groups, signed


def odd_primes(limit, t):
    marked = bytearray(limit + 1)
    for i in range(2, isqrt(limit) + 1):
        if not marked[i]:
            for j in range(i*i, limit + 1, i):
                marked[j] = 1
    qs = [i for i in range(3, limit + 1, 2) if not marked[i]][:t]
    assert len(qs) == t
    assert all(all(q % d for d in range(2, isqrt(q) + 1)) for q in qs)
    return qs


def check_rounds(n, e, M, p, groups, signed, stats):
    B = (n*M) ** (2+p)
    t = (2*B).bit_length()
    limit = 8*(t+2)*((t+1).bit_length()+1)
    b = limit.bit_length()
    k = b*t + 1
    qs = odd_primes(limit, t)
    assert 2*B < 1 << t <= prod(qs) < 1 << k
    assert t <= (2+p)*(2+(n+e+1).bit_length()+M.bit_length())

    # Direct enumeration uses distinct images. Each partition term lets
    # different blocks choose the same image, with one product per block.
    rows = [[(3*i + x*x + i*x) % (2*M+1) - M for x in range(n)] for i in range(p)]
    z = sum(prod(rows[i][x] for i, x in enumerate(a)) for a in permutations(range(n), p))
    assert abs(z) <= B
    terms = [signed[part] * prod(sum(prod(rows[i][x] for i in c) for x in range(n))
                                for c in part) for part in groups]
    assert sum(terms) == z

    # Traverse the screened list in pop order. Check every biased CRT
    # prefix for the injection sum and both endpoints of the signed range.
    values = [z, -B, B]
    wide = [0] * len(values)
    m, charge = 1, 0
    for q in reversed(qs):
        assert q <= limit < 1 << b
        fee = sum((q + e + n + 1)*(len(part) + 1) for part in groups)
        assert fee <= factorial(p)*(limit + e + n + 1)*(p + 1)
        charge += fee
        residues = [sum(v % q for v in terms) % q, -B % q, B % q]
        inv = pow(m, -1, q)
        for j, a in enumerate(residues):
            wide[j] += m * ((a + B - wide[j])*inv % q)
            assert wide[j] == (values[j] + B) % (m*q)
        m *= q
        assert m < 1 << k
    assert [a - B for a in wide] == values
    assert charge == sum((q + e + n + 1)*(len(part) + 1) for part in signed for q in qs)
    assert charge <= t*factorial(p)*(limit + e + n + 1)*(p + 1)
    stats.update(cases=1, primes=t, prefixes=t*len(values), calls=t*len(groups), charge=charge)


def check():
    stats = Counter()
    tables = [check_partitions(p, stats) for p in range(9)]
    for n, e, M, p in ((0, 0, 1, 3), (1, 0, 1, 3), (5, 8, 2, 3),
                       (6, 10, 2, 4), (8, 48, 2, 4), (9, 72, 3, 5),
                       (7, 43, 17, 6), (3, 8, 4, 7), (8, 56, 7, 8),
                       (17, 300, 2**32+1, 3)):
        check_rounds(n, e, M, p, *tables[p], stats)
    print('bit_rounds', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
