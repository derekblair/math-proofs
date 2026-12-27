"""Check the bounded prime scan, unary packet size and prime-tagged queries."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial, isqrt, prod

from jump_anchor_replay import expand, numbered
from jump_labels_replay import oracle, words
from jump_modulator_replay import optima, subsets


@cache
def trial(p):
    return p >= 2 and not any(p % d == 0 for d in range(2, p))


def sieve(limit):
    prime = [False, False] + [True] * (limit-1)
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            for n in range(p*p, limit+1, p):
                prime[n] = False
    return [p for p, ok in enumerate(prime) if ok]


def scan(k, threshold):
    return [p for p in range(2**k * threshold + 1) if trial(p) and threshold < p]


def csize(x):
    """Unary leaves, right-associated products and a final nil leaf per list."""
    if isinstance(x, tuple):
        return len(x)-1 + sum(map(csize, x))
    if isinstance(x, list):
        return len(x)+1 + sum(map(csize, x))
    return x+1


def packet(k, threshold, anchors, shift, rows, stats):
    size = csize((k, threshold, anchors, shift, rows))
    assert size == k+threshold+anchors+shift+9+sum(s+t+d+6 for s, t, d in rows)
    assert max(k, anchors, shift, sum(d for _, _, d in rows)) <= threshold
    assert all(0 <= s < t <= anchors and d > 0 for s, t, d in rows)
    assert size <= threshold*(3*threshold+6)+4*threshold+9
    stats['packet sizes'] += 1
    stats['largest packet'] = max(stats['largest packet'], size)


def line(p, anchors, shift, rows):
    windows, owners = expand(anchors, p, shift, rows)
    _, reach = numbered(anchors, windows, owners)
    n = anchors + len(windows) + len(owners)
    covers = {(i, j) for i, j in reach
              if not any((i, z) in reach and (z, j) in reach for z in range(n))}
    edges = {(2*i, 2*i+1) for i in range(n)} | {(2*i, 2*j+1) for i, j in covers}
    matrix = [[(i, j) in edges for j in range(2*n)] for i in range(2*n)]
    return p, ((2*n, matrix), list(range(2*anchors)), max(0, n-1))


def signed(anchors, shift, rows):
    """Sum the signs of subsets carrying shift across every cut, retaining duplicates."""
    return sum((-1)**len(chosen) for chosen in subsets(rows)
               if all(sum(d for s, t, d in chosen if s < i <= t) == shift
                      for i in range(1, anchors+1)))


def check(k, threshold, anchors, shift, items, primes, stats):
    rows = [(s, anchors if t is None else t, d) for s, t, d in reversed(items.values())]
    packet(k, threshold, anchors, shift, rows, stats)
    calls = [line(p, anchors, shift, rows) for p in scan(k, threshold)[:k]]
    assert len(calls) == k and [p for p, _ in calls] == [p for p in primes if p > threshold][:k]
    stats['batches'] += 1
    sink = sum(d for _, t, d in items.values() if t is None)
    mass = sum(d for _, _, d in items.values())
    expected_size = 1
    for p, ((N, matrix), deleted, optimum) in calls:
        labels, _, generators, _, pads = oracle(anchors, p, shift, items)
        n = len(labels)
        assert all(b >= 0 for b in pads) and n+shift == anchors*p+sink
        assert N == 2*n <= 16 and deleted == list(range(2*anchors))
        edges = {(i, j) for i, row in enumerate(matrix) for j, bit in enumerate(row) if bit}
        count = sum(1 for _ in words(set(labels), generators))
        assert optima(N, edges)[:2] == (optimum, count)
        b = len(deleted)
        expected_size += 2*N*N+3*N+len(edges)+b*(b-1)//2+2*b+optimum+p+10
        stats['lifted counts'] += 1
        stats['maximum vertices'] = max(stats['maximum vertices'], N)
        if 0 < anchors < p and shift+1+mass < p and shift <= sink < shift+p:
            u, rem = divmod(factorial(n), p**anchors)
            assert rem == 0 and u % p != 0
            sign = signed(anchors, shift, rows)
            weight = factorial(anchors)*prod(d for _, _, d in rows)
            assert (weight*count-u*sign) % p == 0
            stats['signed residues'] += 1
            stats[f'sign {sign}'] += 1
    assert csize(calls) == expected_size
    stats['largest output'] = max(stats['largest output'], expected_size)


def reconstruction(stats):
    """Start at the decoded residues, independently of the network and its oracle."""
    for n in range(6):
        for graph in subsets(list(combinations(range(n), 2))):
            edges = set(graph)
            directed = edges | {(v, u) for u, v in edges}
            for k in range(2, 5):
                count = sum(all(e in edges for e in combinations(vertices, 2))
                            for vertices in combinations(range(n), k))
                # One vertex per colour. Repetitions fail because there are no loops.
                coloured = sum(all(e in directed for e in combinations(word, 2))
                               for word in product(range(n), repeat=k))
                primes = scan(k, max(1, n))[:k]
                assert len(primes) == k and prod(primes) > n**k
                lift, modulus = 0, 1
                for p in primes:
                    lift = next(t for t in range(lift, modulus*p, modulus)
                                if t % p == coloured % p)
                    modulus *= p
                assert lift == coloured and divmod(lift, factorial(k)) == (count, 0)
                stats['reconstructions'] += 1
                stats['positive counts'] += count > 0
                stats['above first prime'] += coloured >= primes[0]


def main():
    stats = Counter()
    primes = sieve(2**6 * 50)
    for k in range(7):
        for threshold in range(1, 51):
            high = 2**k * threshold
            ps = scan(k, threshold)
            assert ps == [p for p in primes if threshold < p <= high]
            assert len(ps) >= k and len(set(ps[:k])) == k
            stats['scans'] += 1
            stats['inclusive endpoint'] += high in ps
            if k <= threshold:
                packet(k, threshold, threshold, threshold,
                       [(threshold-1, threshold, 1)]*threshold, stats)

    examples = [
        (0, 1, 0, 0, {}),
        (1, 1, 0, 0, {}),
        (2, 2, 1, 0, {}),
        (2, 4, 1, 1, {'a': (0, None, 1), 'b': (0, None, 1)}),
        (1, 5, 1, 2, {'a': (0, None, 1), 'b': (0, None, 1)}),
        (2, 4, 1, 1, {'a': (0, None, 2)}),
        (1, 5, 1, 2, {'a': (0, None, 2)}),
        (1, 2, 2, 0, {'a': (0, 1, 1)}),
        (1, 2, 2, 0, {'a': (1, None, 1)}),
        (1, 2, 2, 1, {'a': (0, 1, 1), 'b': (1, None, 1)}),
    ]
    for example in examples:
        check(*example, primes, stats)
    reconstruction(stats)
    assert stats['reconstructions'] == 3300 and stats['above first prime'] > 0
    assert all(stats[key] for key in ('inclusive endpoint', 'sign -2', 'sign 0', 'sign 1'))
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
