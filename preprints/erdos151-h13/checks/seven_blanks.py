"""Seven blanks, private contacts and the long-row counts in §§350–357."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from blank_partitions import previous
from count_triples import triples
from eight_private import groups
from rounded import after_floor39
from triple_partitions import external_pass


def ordered_graphs():
    """Triangle-free graphs in nondecreasing degree order with cap three."""
    graph = [0]*7
    fours = [sum(1 << i for i in v) for v in combinations(range(7), 4)]

    def visit(i):
        if i == 7:
            if all(any(m >> j & 1 and m & graph[j] for j in range(7)) for m in fours):
                yield tuple(graph)
            return
        pool = [j for j in range(i+1, 7) if graph[j].bit_count() < 3 and not graph[i] & graph[j]]
        old = graph[i]
        for n in range(4-old.bit_count()):
            if i and n+old.bit_count() < graph[i-1].bit_count():
                continue
            for hit in combinations(pool, n):
                graph[i] = old | sum(1 << j for j in hit)
                for j in hit:
                    graph[j] |= 1 << i
                yield from visit(i+1)
                for j in hit:
                    graph[j] ^= 1 << i
                graph[i] = old

    yield from visit(0)


def orbit(graph):
    classes = [tuple(i for i, row in enumerate(graph) if row.bit_count() == d)
               for d in range(4)]
    for parts in product(*(permutations(c) for c in classes)):
        order = sum(parts, ())
        yield tuple(sum(1 << j for j, v in enumerate(order) if graph[u] >> v & 1)
                    for u in order)


def join(degrees, options, sizes):
    """Combine exact private contact counts. Reserve just one further
    contact whenever any mark is missed, even if several are missed.
    """
    cap = tuple(8-d for d in degrees)
    if any(not options[g] for g in sizes):
        return set()
    minimum = [min(map(sum, options[g])) for g in sizes]
    states = {((0,)*7, 0)}
    for k, g in enumerate(sizes):
        following = set()
        room = sum(cap)-sum(minimum[k+1:])
        for used, missed in states:
            for hits in options[g]:
                need = missed | sum(1 << i for i, n in enumerate(hits) if not n)
                if sum(used)+sum(hits)+need.bit_count() > room:
                    continue
                row = tuple(x+y for x, y in zip(used, hits))
                if all(n+(need >> i & 1) <= cap[i] for i, n in enumerate(row)):
                    following.add((row, need))
        states = following
    return states


def verify_groups():
    remaining = set(ordered_graphs())
    ordered = len(remaining)
    cases = Counter()
    sizes = [p for p in combinations_with_replacement(range(4, -1, -1), 6) if sum(p) == 19]
    assert (4, 3, 3, 3, 3, 3) in sizes
    total = tight = controls = 0
    while remaining:
        graph = min(remaining)
        copies = set(orbit(graph))
        assert copies <= remaining
        remaining -= copies
        degrees = tuple(m.bit_count() for m in graph)
        x = sum(degrees)
        cases[x//2] += 1
        free = [m for m in range(128) if all(not (m >> i & 1 and m & row)
                                              for i, row in enumerate(graph))]
        options = [set() for _ in range(5)]
        for g in range(5):
            for group in groups(free, g):
                total += 1
                hits = tuple(sum(m >> i & 1 for m in group) for i in range(7))
                options[g].add(hits)
                assert all(d+h <= 4 and (d != 1 or h >= g-2) for d, h in zip(degrees, hits))
                assert sum(hits) >= (4*g-6 if x < 16 else 5*g-10)
                if g != 3:
                    continue
                missed = [i for i in range(7) if not hits[i]]
                assert all(graph[i] >> j & 1 for i, j in combinations(missed, 2))
                for i in missed:
                    assert sum(h for j, h in enumerate(hits) if not graph[i] >> j & 1) >= 9-2*degrees[i]
                if x == 12 and sum(hits) == 6 and all(h == 1 for d, h in zip(degrees, hits) if d == 1):
                    tight += 1
                    assert len(missed) == 2 and hits.count(2) == 1
                    v = hits.index(2)
                    assert all((graph[v] >> i & 1) == (d == 2 and h == 1)
                               for i, (d, h) in enumerate(zip(degrees, hits)))
        assert all(not join(degrees, options, p) for p in sizes)
        if x == 12:
            # Test the same join with six small groups instead, using
            # just the tight patterns with one contact per leaf.
            tight_rows = {h for h in options[3] if sum(h) == 6 and h[:2] == (1, 1)}
            assert len(tight_rows) == 5
            controls = len(join(degrees, {3: tight_rows}, (3,)*6))
    assert ordered == 828 and cases == {6: 1, 7: 2, 8: 3, 9: 2, 10: 1}
    assert (total, tight, len(sizes), controls) == (2782, 5, 6, 5)
    print('ordered graphs', ordered, 'orbits by edge count', sorted(cases.items()))
    print('group patterns', total, 'six-contact patterns', tight,
          'partitions', len(sizes), 'survivors', 0, 'control states', controls)


def payments():
    # At a nonleaf, a repeated group requires a positive neighbor.
    # Enumerate the five small entries separately at both ends.
    allowed = []
    for d in (1, 2, 3):
        for full in range(2 if d == 1 else 1, 5-d):
            for row in product(range(5-d), repeat=5):
                if d == 1 and min(row) < 1:
                    continue
                f = full+sum(row)
                if d+f+(0 in row) > 8:
                    continue
                assert 2*d+f+full <= 11
                assert d != 1 or (full == 2 and row == (1,)*5)
                if d == 2:
                    assert row.count(2) <= 2
                    allowed.append(row)
    pairs = Counter()
    for a, b in product(allowed, repeat=2):
        if all(x+y for x, y in zip(a, b)):
            pairs[a.count(2)+b.count(2)] += 1
    assert len(allowed) == 148 and pairs == {0: 555, 1: 1160, 2: 610, 3: 60}
    print('degree-two rows', len(allowed), 'nonadjacent pairs by repeats', sorted(pairs.items()))


def census():
    before, after, combined = [], [], []
    for e, incidences in zip(range(126, 131), [(41,), (40, 41, 42), (40, 41, 42), (40, 41), ()]):
        old = {(t, p, s) for t, p, s in triples(e) if previous(e, t, p, s)
               and (t != 8 or p <= 15) and (e != 126 or s+2*t+p <= 74)
               and not (e <= 128 and (t, p, s) == (4, 24, 39))}
        new = set()
        for t, p, s in after_floor39(e):
            excess = s+2*t+p-68
            if e <= 128 and excess > (6 if e == 126 else 7):
                continue
            if e == 126 and (s < 40 or (s == 40 and excess > 3)):
                continue
            if s == 39 and (t >= 6 or (e <= 128 and
                    ((t == 4 and p > 23) or (t == 5 and p not in (20, 21))))):
                continue
            if (t != 8 or p <= 15) and (t != 7 or p <= 18):
                new.add((t, p, s))
        removed = {(7, 19, s) for s in incidences}
        assert removed <= old and new == old-removed and all(map(external_pass, removed))
        assert {r for r in new if not external_pass(r)} == new & {(8, 15, 40), (8, 15, 41)}
        before.append(len(old))
        after.append(len(new))
        combined.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(removed))
    assert before == [413, 404, 317, 206, 96] and sum(before) == 1436
    assert after == [412, 401, 314, 204, 96] and sum(after) == 1427
    assert combined == [410, 399, 312, 203, 96] and sum(combined) == 1420
    print('source', after, sum(after), 'with external exclusions', combined, sum(combined))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    verify_groups()
    payments()
    census()
