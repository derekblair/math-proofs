#!/usr/bin/env python3
"""Exact independent finite replays for block-dilation minimum exponents."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb


def count(automaton, word):
    alphabet, edges, start, final = automaton
    ways = Counter({q: 1 for q in start})
    for a in word:
        assert a in alphabet
        nxt = Counter()
        for q, multiplicity in ways.items():
            for t in edges.get((q, a), ()):
                nxt[t] += multiplicity
        ways = nxt
    return sum(ways[q] for q in final)


def unary_base():
    return ((0,), {(0, 0): {0, 1}, (1, 0): {1, 2}, (2, 0): {2}}, {0}, {2})


def dilate(aut):
    """Generate reachable literal transitions for the ordinary two-branch NFA."""
    alph, old, ini, fin = aut
    assert alph == tuple(range(len(alph)))
    pad = len(alph)
    new_alph = (*alph, pad)
    start = {(0, q, 0, False, False) for q in ini}
    start.add((1, frozenset(ini), 0, False, False))
    pending = list(start)
    reachable = set(start)
    edges, final = {}, set()
    while pending:
        u = pending.pop()
        branch, q, mask, inpad, seen = u
        if seen and not inpad and ((branch == 0 and q in fin) or
                                  (branch == 1 and mask == 3 and q & fin)):
            final.add(u)
        for a in new_alph:
            if a == pad:
                choices = range(4) if branch == 1 and mask == 0 else (
                    (mask, 3) if branch == 1 and mask in (1, 2) else (mask,))
                targets = {(branch, q, b, True, seen) for b in choices}
            elif not inpad:
                targets = set()
            elif branch == 0:
                targets = {(0, t, 0, False, True) for t in old.get((q, a), ())}
            elif mask in (0, 3):
                subset = frozenset(t for s in q for t in old.get((s, a), ()))
                targets = {(1, subset, mask, False, True)}
            else:
                targets = set()
            edges[u, a] = targets
            pending.extend(targets - reachable)
            reachable |= targets
    return new_alph, edges, start, final


def binary(aut, width):
    alph, old, ini, fin = aut
    assert len(alph) <= (1 << width)
    edges = defaultdict(set)
    remap = lambda p: (0, p)
    codes = {a: tuple(map(int, f"{a:0{width}b}")) for a in alph}
    finals = {remap(p) for p in fin}
    for (p, a), targets in old.items():
        for q in targets:
            route = [remap(p)]
            route.extend((1, p, a, q, i) for i in range(1, width))
            route.append(remap(q))
            for s, x, t in zip(route, codes[a], route[1:]):
                edges[s, x].add(t)
    for p in fin:
        s = remap(p)
        for i in range(1, width):
            t = (2, p, i)
            edges[s, 0].add(t)
            finals.add(t)
            s = t
    return ((0, 1), edges, {remap(p) for p in ini}, finals), codes


def independent_dilation_score(base, word, pad):
    blocks = []
    n = 0
    decoded = []
    for a in word:
        if a == pad:
            n += 1
        elif not n:
            return 0
        else:
            blocks.append(n)
            decoded.append(a)
            n = 0
    if n or not decoded:
        return 0
    val = count(base, decoded)
    return (val + sum(s * s for s in blocks)) if val else 0


def compositions(n, m):
    if m == 1:
        yield (n,)
    else:
        for a in range(1, n - m + 2):
            for tail in compositions(n - a, m - 1):
                yield (a, *tail)


def pad_cost(m, s):
    q, r = divmod(s, m)
    return m * q * q + r * (2 * q + 1)


def minimum_sequence(base):
    N = len(base) - 1
    result = [0] * (N + 1)
    for n in range(1, N + 1):
        result[n] = min((base[m] + pad_cost(m, n - m)
                         for m in range(1, n // 2 + 1) if base[m]),
                        default=0)
    return result


def main():
    base = unary_base()
    first, second = dilate(base), dilate(dilate(base))
    tested = 0
    for original, inflated, cap in [(base, first, 12), (first, second, 9)]:
        for n in range(cap + 1):
            for w in product(inflated[0], repeat=n):
                assert count(inflated, w) == independent_dilation_score(
                    original, w, inflated[0][-1])
                tested += 1
    print("Ordinary accepted-path counts matched:", tested)

    coded, codes = binary(first, width=3)
    tested = 0
    for n in range(9):
        for w in product(first[0], repeat=n):
            val = count(first, w)
            bits = tuple(b for a in w for b in codes[a])
            for r in range(3):
                assert count(coded, bits + (0,) * r) == val
                if r > 0:
                    assert count(coded, bits + (0,) * (r - 1) + (1,)) == 0
                tested += 1
    print("Binary code-and-tail checks:", tested)

    tested = 0
    for s in range(1, 17):
        for m in range(1, s + 1):
            all_costs = [sum(x * x for x in xs) for xs in compositions(s, m)]
            assert min(all_costs) == pad_cost(m, s)
            tested += len(all_costs)
    print("Positive compositions exhaustively checked:", tested)

    N = 2500
    values = [comb(n, 2) for n in range(N + 1)]
    a, c = Fraction(2), 0.5
    print("stage exponent exact f(2500) observed / limiting coefficient")
    for stage in range(6):
        assert a == Fraction(2 ** (stage + 1), 2 ** (stage + 1) - 1)
        assert all(values[n] > 0 for n in range(2 ** (stage + 1), N + 1))
        print(stage, str(a), values[N], f"{values[N] / (c * N ** float(a)):.8f}")
        if stage < 5:
            values = minimum_sequence(values)
            j = float(a)
            c = (1 + j) * c ** (1 / (1 + j)) * j ** (-j / (1 + j))
            a = 2 * a / (a + 1)


if __name__ == "__main__":
    main()
