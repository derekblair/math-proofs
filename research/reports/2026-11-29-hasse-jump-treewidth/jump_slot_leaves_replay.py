"""Recover conditioned counts and indices using plain signed Hasse histograms."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, factorial
from random import Random

from jump_dag_covers_replay import presentation
from jump_extrema_tables_replay import coefficients, solve, union
from jump_orientation_replay import evaluate, feasible
from jump_required_subsets_signed_replay import cover_reduction, direct


def attach(t, n, k, copies):
    """Replace each original leaf. Only the current group uses label k."""
    spare, retired = k, k+1
    added = set()

    def visit(node):
        op, *args = node
        if op == "empty":
            return node
        if op == "fork":
            return "fork", visit(args[0]), visit(args[1])
        if op != "leaf":
            i, j, child = args
            return op, i, j, visit(child)
        x, i = args
        for out in (False, True):
            m = copies.get((x, out), 0)
            if not m:
                continue
            start = n + len(added)
            group = range(start, start+m)
            added.update((x, y) if out else (y, x) for y in group)
            leaves = union([("leaf", y, spare) for y in group])
            a, b = (i, spare) if out else (spare, i)
            node = "paint", spare, retired, ("link", a, b, ("fork", node, leaves))
        return node

    return visit(t), added


@cache
def weights(d, i):
    """Ascending coefficients of d! times the ith Lagrange basis on 0,...,d."""
    p = [(-1)**(d-i) * comb(d, i)]
    for r in range(d+1):
        if r != i:
            p = [x-r*y for x, y in zip([0]+p, p+[0])]
    return p


def interpolate(sample, n, slots, prefix):
    """All conditioned sizes. The two interpolation denominators are factorials."""
    u, v = prefix.count(0), prefix.count(1)
    den = factorial(u)*factorial(v)
    result = [0]*max(n, 1)
    for a, b in product(range(u+1), range(v+1)):
        counts = tuple((a, b)[bit] for bit in prefix)
        hist = sample(counts + (0,)*(len(slots)-len(prefix)))
        for q, w in enumerate(weights(v, b)):
            scale = weights(u, a)[u] * (-1)**q * w
            for j in range(len(result)):
                result[j] += scale * hist.get(j+u+q, 0)
    assert all(c >= 0 and c % den == 0 for c in result)
    return {j: c//den for j, c in enumerate(result) if c}


def recover(slots, word, edges):
    """Repeatedly match a marked tail with a unique remaining candidate."""
    tails = {x for (x, out), bit in zip(slots, word) if out and bit}
    heads = {x for (x, out), bit in zip(slots, word) if not out and bit}
    selected = set()
    while tails:
        for x in sorted(tails):
            candidates = [y for y in heads if (x, y) in edges]
            if len(candidates) == 1:
                y, = candidates
                selected.add((x, y))
                tails.remove(x)
                heads.remove(y)
                break
        else:
            raise AssertionError("No forced arc")
    assert not heads
    return selected


def expansion(words, counts):
    """Independently multiply one linear factor for each free marked slot."""
    result = Counter()
    for word, selection in words.items():
        poly = Counter({len(selection): 1})
        for bit, m in zip(word, counts):
            if not bit and m:
                poly.update({j+1: m*c for j, c in poly.items()})
        result.update(poly)
    return result


def check(n, edges, stats, full=False, stress=None):
    k = max(n, 1)
    t, _ = presentation(list(range(n)), edges, Random(19631))
    # Suppress bits forced to zero by absence of any incident cover, except
    # in the full-vector checks. True denotes the outgoing slot.
    active = {(x, True) for x, _ in edges} | {(y, False) for _, y in edges}
    slots = [s for s in product(range(n), (False, True)) if full or s in active]
    family = feasible(n, edges)
    words = {}
    for selection in family:
        occupied = {(x, True) for x, _ in selection} | {(y, False) for _, y in selection}
        word = tuple(int(s in occupied) for s in slots)
        assert word not in words and recover(slots, word, edges) == selection
        words[word] = selection

    @cache
    def sample(counts):
        u, added = attach(t, n, k, dict(zip(slots, counts)))
        m = n + sum(counts)
        colors, actual, _ = evaluate(u, range(k+2), True)
        assert set(colors) == set(range(m)) and actual == edges | added
        assert all(colors[y] == k+1 for y in range(n, m))
        assert set(cover_reduction(m, actual)) == actual
        labels, live, table = solve(u, lambda _i, _j: False, audit=False)
        assert labels == colors and live == actual
        hist = coefficients(m, table)
        assert hist == expansion(words, counts)
        if m <= 6:
            assert hist == direct(m, actual)
            stats["literal augmented"] += 1
        stats["histograms"] += 1
        stats["max vertices"] = max(stats["max vertices"], m)
        return hist

    @cache
    def query(prefix):
        hist = interpolate(sample, n, slots, prefix)
        expected = Counter(len(s) for w, s in words.items() if w[:len(prefix)] == prefix)
        assert hist == expected
        stats["prefixes"] += 1
        stats["empty prefixes"] += not hist
        stats["grid evaluations"] += (1+prefix.count(0))*(1+prefix.count(1))
        return hist

    for j, count in query(()).items():
        ordered = sorted(w for w, s in words.items() if len(s) == j)
        assert len(ordered) == count
        for i, expected in enumerate(ordered):
            rank = sum(query(expected[:h] + (0,)).get(j, 0)
                       for h, bit in enumerate(expected) if bit)
            assert rank == i
            word, residual = (), i
            for _ in slots:
                zero = query(word + (0,)).get(j, 0)
                bit = int(residual >= zero)
                residual -= bit*zero
                word += (bit,)
                assert residual < query(word).get(j, 0)
            assert word == expected and residual == 0 and query(word)[j] == 1
            stats["indices"] += 1
    if stress is not None:
        print(f"copies={stress}", sample(stress))
    stats["orders"] += 1


def main():
    stats = Counter()
    for n in range(4):
        pairs = list(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for e, b in zip(pairs, bits) if b])
                  for bits in product((0, 1), repeat=len(pairs))}
        for graph in sorted(graphs):
            check(n, set(graph), stats)
    print(dict(sorted(stats.items())))
    extra = Counter()
    check(1, set(), extra, full=True)
    check(2, {(0, 1)}, extra, full=True, stress=(0, 17, 23, 0))
    check(4, set(product((0, 1), (2, 3))), extra)
    check(4, {(0, 2), (0, 3), (1, 3)}, extra)
    print(dict(sorted(extra.items())))


if __name__ == "__main__":
    main()
