"""Exercise the arithmetic on direct lift counts and independent synthetic reports."""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial, prod

from jump_labels_replay import oracle, words
from jump_modulator_replay import optima, subsets
from jump_prime_batch_replay import line, signed


def fold(xs, start, multiply, stats):
    acc = start
    width = start.bit_length() + sum(x.bit_length() + 1 for x in xs)
    for x in xs:
        assert acc.bit_length() + x.bit_length() + 1 <= width
        acc = acc * x if multiply else acc + x
        stats['steps'] += 1
        stats['peak bits'] = max(stats['peak bits'], acc.bit_length())
    assert acc.bit_length() <= width
    return acc


def join(rows, stats):
    modulus = fold([p for p, _ in rows], 1, True, stats)
    parts = [(modulus // p)**(p-1) * a for p, a in rows]
    for i, (p, a) in enumerate(rows):
        assert all(x % p == (a % p if i == j else 0) for j, x in enumerate(parts))
    return fold(parts, 0, False, stats) % modulus


def decode(k, K, sizes, p, n, a, stats):
    u, rem = divmod(factorial(n), p**K)
    assert rem == 0 and u % p
    factor = factorial(K) * prod(sizes)
    # Same full powers as the machine expression, including p = 2.
    value = (p-1)**(k+1) * (u**(p-2) * (factor * (a % p)))
    stats['decoder peak bits'] = max(stats['decoder peak bits'], value.bit_length())
    expected = (-1)**(4*(k*(k-1)//2)+k+1) * pow(u, -1, p) * factor * a
    assert value % p == expected % p
    return value % p


def actual(stats):
    for p in (2, 3, 5, 7):
        for K in range(1, min(3, p)):
            choices = [(s, t, d) for s in range(K) for t in range(s+1, K+1) for d in (1, 2)]
            for rows in [(), *[(x,) for x in choices], *product(choices, repeat=2)]:
                sink = sum(d for _, t, d in rows if t == K)
                for T in range(sink+1):
                    if T+1+sum(d for _, _, d in rows) >= p or K*p+sink-T > 8:
                        continue
                    items = {i: (s, None if t == K else t, d) for i, (s, t, d) in enumerate(rows)}
                    labels, _, arcs, _, _ = oracle(K, p, T, items)
                    _, ((N, matrix), _, best) = line(p, K, T, rows)
                    edges = {(i, j) for i, row in enumerate(matrix) for j, b in enumerate(row) if b}
                    score, count, _ = optima(N, edges)
                    assert (score, count) == (best, sum(1 for _ in words(set(labels), arcs)))
                    for k in (2, 3):
                        out = decode(k, K, [d for _, _, d in rows], p, N//2, count, stats)
                        assert out == ((-1)**(k+1) * signed(K, T, rows)) % p
                    stats['direct lifts'] += 1
                    stats['direct p=2'] += p == 2
                    stats['direct duplicate'] += len(rows) > len(set(rows))
                    stats['maximum vertices'] = max(stats['maximum vertices'], N)


def synthetic(stats):
    """Small surrogate moduli, unit and factors. No large network is queried."""
    for n in range(6):
        for edge_list in subsets(list(combinations(range(n), 2))):
            edges = set(edge_list)
            both = edges | {(y, x) for x, y in edges}
            for k in range(5):
                plain = sum(all(xy in edges for xy in combinations(vs, 2))
                            for vs in combinations(range(n), k))
                assert plain.bit_length() <= n+1
                assert (plain.bit_length()+1)**2 <= 4*(n+k+1)**2
                assert (plain > 0) == any(
                    all(xy in both for xy in combinations(vs, 2))
                    for vs in product(range(n), repeat=k))
                stats['decision comparisons'] += 1
                if k < 2:
                    assert plain == (1 if k == 0 else n)
                    stats['small k'] += 1
                    continue
                ordered = sum(all(xy in both for xy in combinations(vs, 2))
                              for vs in product(range(n), repeat=k))
                K, sizes = k*k+1, [1, 2, 2, n+1]
                ps = (19, 23, 29, 31)[:k]
                rows = []
                for p in ps:
                    N = K*p + n
                    u = factorial(N) // p**K
                    # Choose a large representative of the right class independently.
                    factor = factorial(K) * prod(sizes)
                    reply = (-1)**(k+1)*ordered*u*pow(factor, -1, p) % p + p*2**400
                    r = decode(k, K, sizes, p, N, reply, stats)
                    assert r == ordered % p
                    rows.append((p, r))
                lifted = join(rows, stats)
                assert ordered == lifted and divmod(lifted, factorial(k)) == (plain, 0)
                stats['synthetic graphs'] += 1
                stats['wrapped counts'] += lifted >= ps[0]


def main():
    stats = Counter()
    for ps in subsets([2, 3, 5, 7]):
        for order in permutations(ps):
            for x in range(prod(ps)):
                assert join([(p, x % p + 2*p) for p in order], stats) == x
                stats['all residues'] += 1
    assert fold([2**500, 2**700, 0], 1, True, stats) == 0
    actual(stats)
    synthetic(stats)
    assert stats['direct p=2'] and stats['direct duplicate'] and stats['wrapped counts']
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
