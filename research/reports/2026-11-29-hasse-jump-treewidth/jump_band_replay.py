"""Check a direct expression from the numbered profile quotient.

Use the actual postorder instructions. Read the same tape in both modes
against the original covers. The first occurrences choose the numbering.
This tests neither bandwidth minimization nor minimum-palette discovery.
"""

from collections import Counter
from itertools import permutations, product
from random import Random

from jump_assembly_replay import least, target
from jump_expression_search_replay import clean, interpret
from jump_profiles_replay import inflate, orders, quotient, rename


def sweep(r, edges):
    # The descending queue is read backwards. Before each leaf, move
    # every old vertex with its live colour to the retired colour zero.
    b = max((abs(i-j) for i, j in edges), default=0)
    assert b <= max(0, r-1)
    ink = [i % (b+1) + 1 for i in range(r)]
    tape = [(0, 0, 0)]
    for i in range(r):
        live = ink[max(0, i-b):i+1]
        assert len(live) == len(set(live))
        tape.extend([(3, ink[i], 0), (1, ink[i], i), (2, 0, 0)])
        earlier = range(i-1, -1, -1)
        contacts = ([(i, j) for j in earlier if (i, j) in edges] +
                    [(j, i) for j in earlier if (j, i) in edges])
        for x, y in reversed(contacts):
            assert ink[x] in live and ink[y] in live and ink[x] != ink[y]
            tape.append((4, ink[x], ink[y]))
    assert len(tape) == 1+3*r+len(edges) <= (r+1)**2
    final = tuple(0 if i+b < r-1 else ink[i] for i in range(r))
    return b, tuple(tape), final


def check(n, rel, stats, oracle=False):
    labels, roots, g, h = quotient(n, rel, stats)
    r = len(roots)
    b, reduced, colours = sweep(r, h)
    full = inflate(labels, reduced)
    assert clean(full) and clean(reduced)
    assert len(full) <= 2*n + (b+1)*r + 1
    assert b <= max((abs(x-y) for x, y in g), default=0)
    assert len(full)+2*r == len(reduced)+2*n <= (r+1)**2 + 2*n
    for directed in (False, True):
        assert interpret(reduced, r, b+2, directed) == (colours, target(h, directed))
        expected = tuple(colours[label] for label in labels)
        graph = target(g, directed)
        assert interpret(full, n, b+2, directed) == (expected, graph)
        if oracle:
            k, _ = least(n, directed, graph)
            assert 1 <= k <= b+2
            stats['least comparisons'] += 1
            stats['excess palette'] += k < b+2
        stats['full readings'] += 1
    stats['colour reuses'] += colours.count(0)
    stats['reverse arcs'] += sum(x > y for x, y in h)
    stats['instructions'] += len(full)
    stats['expanded leaves'] += n-r
    stats['max band'] = max(stats['max band'], b)
    return b


def layered(levels):
    return frozenset((x, y) for x, y in product(range(len(levels)), repeat=2)
                     if levels[x] < levels[y])


def larger(stats):
    rng = Random(75196)
    for n in (4, 8, 16, 32, 64, 128):
        assert check(n, layered(range(n)), stats) == 1
        assert check(n, layered(range(n-1, -1, -1)), stats) == 1
        # One edge between the extreme names forces the maximal band.
        assert check(n, layered([0, *range(2, n), 1]), stats) == n-1
    for r in (1, 2, 3, 5, 8, 16, 24):
        levels = [i for i in range(r) for _ in range(rng.randint(2, 6))]
        assert check(len(levels), layered(levels), stats) == int(r > 1)
        for _ in range(4):
            rng.shuffle(levels)
            b = check(len(levels), layered(levels), stats)
            first = list(dict.fromkeys(levels))
            assert b == max((abs(first.index(i)-first.index(i+1))
                             for i in range(r-1)), default=0)
    # A graph with many contacts and no repeated order profiles.
    for r in (4, 8, 16, 24):
        rel = frozenset((i, j+r) for i in range(r) for j in range(r) if i <= j)
        names = list(range(2*r))
        rng.shuffle(names)
        check(2*r, rename(rel, names), stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    small = Counter()
    for n in range(6):
        for rel in {rename(r, p) for r in orders(n) for p in permutations(range(n))}:
            check(n, rel, small, n <= 4)
    assert small['orders'] == 4474 and small['least comparisons'] == 486
    assert small['excess palette'] and small['reverse arcs'] and small['colour reuses']
    print('labelled', dict(sorted(small.items())))
    big = Counter()
    larger(big)
    assert big['orders'] == 57 and big['compressed'] == 35
    print('larger', dict(sorted(big.items())))
