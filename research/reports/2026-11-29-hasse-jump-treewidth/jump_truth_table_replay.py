"""Polynomial prime prefixes, one-bit tests and exact compressed transcripts."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial, perm, prod

from jump_arithmetic_replay import join
from jump_labels_replay import oracle, words
from jump_modulator_replay import optima, subsets
from jump_network_replay import emit, fields, keys
from jump_prime_batch_replay import line, sieve, signed, trial


def ceiling(k, d):
    return (32*(d+24*k+1))**4


def prefix(k, d, bound):
    # Evaluate only the prefix used by the emitter.
    out = []
    for p in range(d+1, bound+1):
        if len(out) == k:
            break
        if trial(p):
            out.append(p)
    return out + [0]*(k-len(out))


def windows(stats):
    primes = sieve(4096)
    for d in range(101):
        later = [p for p in primes if p > d]
        for k in [*range(13), 24, 48, 64, 96, 128]:
            b, m = d+24*k, d+20*k
            cap = ceiling(k, d)
            assert cap**k <= 2**(24*k)*(m+1)**(4*k) <= factorial(b)*2**b
            assert prefix(k, d, cap) == later[:k]
            old, new = d*2**k, cap if d else 0
            assert prefix(k, d, old) == prefix(k, d, new)
            stats['windows'] += 1
            stats['zero threshold'] += not d
            stats['quartic smaller'] += new < old
            stats['doubling smaller'] += old < new


def exact(K, p, shift, rows):
    """Count labelled extensions without computing a residue or a clique.

    Fix the last owner. The preceding owners and their leaves form
    a shorter word. Insert the last owner's distinct leaves into any
    ordered selection of positions before it.
    """
    mass = [p]*K + [d for _, _, d in rows]
    mass[0] -= shift
    required = [0] + [1 << (i-1) for i in range(1, K)]
    for i, (s, t, d) in enumerate(rows, K):
        assert 0 <= s < t <= K
        required.append(1 << s)
        if t < K:
            mass[t] -= d
            required[t] |= 1 << i
    assert min(mass) > 0

    @cache
    def count(mask):
        if not mask:
            return 1
        live = [i for i in range(len(mass)) if mask >> i & 1]
        n = sum(mass[i] for i in live)
        blocked = 0
        for i in live:
            blocked |= required[i]
        return sum(count(mask ^ (1 << i))*perm(n-1, mass[i]-1)
                   for i in live if not (blocked >> i & 1))

    result = count((1 << len(mass))-1)
    count.cache_clear()
    return sum(mass), result


def direct(stats):
    for K, p in [(1, 2), (1, 3), (1, 5), (1, 7), (2, 3), (2, 5)]:
        choices = [(s, t, d) for s in range(K) for t in range(s+1, K+1) for d in (1, 2)]
        for rows in [(), *[(e,) for e in choices], *product(choices, repeat=2)]:
            sink = sum(d for _, t, d in rows if t == K)
            for T in range(sink+1):
                if T+1+sum(d for _, _, d in rows) >= p or K*p+sink-T > 10:
                    continue
                n, answer = exact(K, p, T, rows)
                assert n == K*p+sink-T
                assert (answer % p == 0) == (signed(K, T, rows) % p == 0)
                if n <= 8:
                    items = {i: (s, None if t == K else t, d)
                             for i, (s, t, d) in enumerate(rows)}
                    labels, _, arcs, _, _ = oracle(K, p, T, items)
                    assert answer == sum(1 for _ in words(set(labels), arcs))
                    _, ((N, matrix), _, best) = line(p, K, T, rows)
                    edges = {(x, y) for x, row in enumerate(matrix)
                             for y, present in enumerate(row) if present}
                    assert optima(N, edges)[:2] == (best, answer)
                    stats['brute comparisons'] += 1
                stats['direct divisible' if answer % p == 0 else 'direct nondivisible'] += 1


def empty_graph(k, stats):
    # Actual triples, thresholds and primes, counted by lift parsimony.
    ps = list(combinations(range(k), 2))
    spec = fields(k, 0)
    _, _, U, H, W = spec
    K, T = k*k+1, W*(H+2*len(ps))+U
    rows = [emit(k, ps, spec, key) for key in keys(k, 0, len(ps), U, [])]
    sizes = [d for _, _, d in rows]
    D = 2+K+T+1+sum(sizes)
    tags = prefix(k, D, ceiling(k, D))
    assert tags == [p for p in sieve(8192) if p > D][:k]
    assert tags == prefix(k, D, (2**k)*D)
    bits, residues = [], []
    for p in tags:
        n, a = exact(K, p, T, rows)
        assert D < p <= ceiling(k, D) and 2*n < 2*(k*k+2)*p
        assert 0 < a and a.bit_length() <= (2*n)**2+1
        assert n+T == K*p + sum(d for _, t, d in rows if t == K)
        u, rem = divmod(factorial(n), p**K)
        assert not rem and u % p
        z = (p-1)**(k+1)*pow(u, p-2, p)*factorial(K)*prod(sizes)*(a % p)
        residues.append((p, z % p))
        bits.append(a % p == 0)
        stats['actual queries'] += 1
        stats['max vertices'] = max(stats['max vertices'], 2*n)
        stats['max reply bits'] = max(stats['max reply bits'], a.bit_length())
        print(f'k={k} D={D} p={p} N={2*n} bits={a.bit_length()} divisible={bits[-1]}')
    assert all(bits) and divmod(join(residues, Counter()), factorial(k)) == (0, 0)


def decision(stats):
    # Surrogate unit-scaled counts isolate the prime tests from the
    # network theorem. The direct checks above use actual counts.
    for n in range(6):
        for graph in subsets(list(combinations(range(n), 2))):
            edges = set(graph)
            both = edges | {(y, x) for x, y in edges}
            for k in range(5):
                exists = any(all(e in edges for e in combinations(vs, 2))
                             for vs in combinations(range(n), k))
                if k < 2:
                    bits = [optima(0, set())[1] % 2 == 0] if k == 0 or n else []
                    stats['small tests'] += 1
                else:
                    d = max(n, k*k+1)
                    tags = prefix(k, d, ceiling(k, d))
                    ordered = sum(all(e in both for e in combinations(vs, 2))
                                  for vs in product(range(n), repeat=k))
                    assert 0 <= ordered <= n**k < prod(tags)
                    bits = []
                    for p in tags:
                        assert all((ordered*u % p == 0) == (ordered % p == 0)
                                   for u in range(1, p))
                        bits.append(ordered % p == 0)
                    stats['mixed bits'] += any(bits) and not all(bits)
                    stats['first bit insufficient'] += bits[0] and not all(bits)
                    stats['synthetic tests'] += 1
                assert len(bits) <= k+1 and (not all(bits)) == exists
    # The strict product bound and distinctness both matter.
    assert all(77 % p == 0 for p in (7, 11))
    assert 7 < 7*7 and all(7 % p == 0 for p in (7, 7))


def main():
    stats = Counter()
    windows(stats)
    direct(stats)
    for k in (2, 3):
        empty_graph(k, stats)
    decision(stats)
    assert stats['first bit insufficient'] and stats['direct nondivisible']
    assert stats['direct divisible'] and stats['actual queries'] == 5
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
