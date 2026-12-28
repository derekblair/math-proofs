"""Bounded level-panel, report palette and signed row price checks.

Run with python3 -B. A single dictionary handles the whole level. A separate
recursive traversal supplies the reference cuts and uses the original lists.
The price checks are integer arithmetic only, independent of host generation.
"""
from collections import Counter
from itertools import permutations, product
from random import Random

from check_archive import c
from check_moment_width import screen
from check_shores import rank
from check_twins import intern, transpose
from check_walk_tail import prices


def addresses(order, width):
    """Follow each vertex by position, retaining leading zeros."""
    result = [None]*len(order)
    for index, x in enumerate(order):
        size, path = len(order), []
        for _ in range(width):
            left = size//2
            path.append(index >= left)
            if path[-1]:
                size -= left
                index -= left
            else:
                size = left
            assert 0 <= index < size
        result[x] = tuple(path)
    return result


def siblings(order, level):
    left, right = order[:len(order)//2], order[len(order)//2:]
    if not level:
        yield left, right
    else:
        yield from siblings(left, level-1)
        yield from siblings(right, level-1)


def panels(raw, order, stats):
    n, e = len(raw), sum(map(len, raw))
    rows = list(map(frozenset, raw))
    seen = Counter()
    for level in range(c(n)):
        address = addresses(order, level+1)
        assert all(len(a) == level+1 for a in address)

        def across(x, y):
            a, b = address[x], address[y]
            return a[:-1] == b[:-1] and a[-1] != b[-1]

        panel = [[y for y in row if across(x, y)] for x, row in enumerate(raw)]
        seen.update((x, y) for x, row in enumerate(panel) for y in row)
        work = Counter()
        canonical = transpose(transpose(panel, work), work)
        reps = intern(canonical, work)
        labels = [rep if panel[x] else None for x, rep in enumerate(reps)]
        distinct = sum(map(len, canonical))
        assert work['visits'] == sum(map(len, panel))+distinct
        assert work['writes'] == 2*distinct
        assert work['insert'] == work['lookup'] == n.bit_length()*distinct

        def read(label, x):
            return label is not None and x in panel[label]

        stats.update(levels=1, distinct=distinct, blank_rows=labels.count(None))
        for left, right in siblings(order, level):
            # A nonempty representative is on the same side as its source.
            # All empty signatures instead share the single None label.
            expected, palette = {frozenset()}, {None}
            r = 0
            for s, t in ((left, right), (right, left)):
                profiles = {x: rows[x].intersection(t) for x in s}
                r = max(r, rank([rows[x] for x in s], t))
                for x in s:
                    assert panel[x] == [y for y in raw[x] if y in t]
                    assert canonical[x] == sorted(profiles[x])
                    assert labels[x] in s if profiles[x] else labels[x] is None
                    expected.add(profiles[x])
                    palette.add(labels[x])
                for x, y in product(s, repeat=2):
                    assert (labels[x] == labels[y]) == (profiles[x] == profiles[y])
                # A single incoming requirement reads the sender's report.
                for i, x in product(s, t):
                    assert read(labels[i], x) == (x in raw[i])
                stats.update(equalities=len(s)**2, incoming=len(s)*len(t))
            actual = {frozenset(x for x in order if read(label, x)) for label in palette}
            assert actual == expected and len(palette) == len(expected) <= 1+2*2**r
            stats.update(splits=1, empty_sides=int(not left or not right))

    assert seen == Counter((x, y) for x, row in enumerate(raw) for y in row if x != y)
    assert seen.total() <= e
    stats.update(hosts=1, raw=e, survivors=seen.total())


def hosts():
    stats = Counter()
    # All loopless directed supports up to four vertices, with repeated entries.
    for n in range(5):
        arcs = tuple(permutations(range(n), 2))
        for mask in range(1 << len(arcs)):
            raw = [[] for _ in range(n)]
            for bit, (x, y) in enumerate(arcs):
                if mask >> bit & 1:
                    raw[x].extend([y]*(1+bit % 3))
            panels(raw, tuple(reversed(range(n))), stats)
    # All small orders of one noisy asymmetric list with loops.
    raw = [[1, 0, 2, 1], [3, 1, 3], [], [3, 0, 2], [5, 4, 2, 5], [2, 3, 2]]
    for order in permutations(range(len(raw))):
        panels(raw, order, stats)
    rng = Random(182)
    for n in (7, 8, 9, 15, 16, 17):
        for _ in range(8):
            raw = [[rng.randrange(n) for _ in range(rng.randrange(3*n))] for _ in range(n)]
            panels(raw, tuple(rng.sample(range(n), n)), stats)
    for n in (8, 16, 32, 64):
        panels([[y for y in range(n) if x//2 != y//2] for x in range(n)], tuple(range(n)), stats)
    assert stats['empty_sides'] and stats['raw'] > stats['survivors'] > stats['distinct']
    return stats


def row_prices():
    """Compare the single-program charge to both forms of the shore allowance."""
    stats = Counter()
    for n, M, p in product((0, 1, 2, 3, 7, 8, 9, 15, 16, 257, 2**32, 2**65+1),
                           (1, 7, 2**32+1), (0, 1, 3, 4, 8)):
        h, u, k = n.bit_length(), M.bit_length(), p+2
        depth = c(n)
        B, T, screening = screen(n, M, p, stats)[4:7]
        port = k.bit_length()+h
        copy = 2*(port+T+2)+3*port+1

        def price(order, length, digits):
            D, A = digits+1, port+digits+1
            count = k*order
            wire, _, run, unit, shared, each, _ = prices(B, T, A, D, u, count)
            frame = D+2+3*A+2*B+1
            init = frame+2*D+1
            prep = 2*(count+length+1)*wire+B+2+length*run+wire+D+2+2*frame
            total = ((length+1)*init+D+1 + (order+1)*screening + T*prep
                     + shared + count*(T*unit+each+copy)+port+1)
            gate = init+T*(2*wire+run)
            vertex = screening+T*2*k*wire+k*(T*unit+each+copy)
            return total, gate, vertex

        def step(q):
            return 11+2**k*(4*(q+q+1)**k+2)

        for r in (0, 1, 2, 3, 4, 8, 16):
            L = 2**depth*(step(2**r)*(depth+1))**k
            for exponent in (None, 0, 1, 2, 4):
                q = 2**r if exponent is None else (h+1)**exponent
                if q < 2**r:
                    continue
                g = 2*(step(q)*(h+1))**k
                digits = h+1+g.bit_length()
                assert L <= (n+1)*g and L.bit_length() <= digits
                upper, gate, vertex = price(n, (n+1)*g, digits)
                once = price(0, 0, digits)[0]
                assert price(n, L, L.bit_length())[0] <= upper
                assert upper == n*(g*gate+vertex)+(g*gate+once)
                stats['exact_rank' if exponent is None else 'small_rank'] += 1
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('level panels', dict(hosts()))
    print('signed row prices', dict(row_prices()))
