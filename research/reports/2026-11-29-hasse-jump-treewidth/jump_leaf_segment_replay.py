"""Check load comparison and shortening on whole mounted leaf tables.

The last entry carries the two tips. Earlier entries and further copies
use an empty padding tip that can itself carry hidden branches. Compare
all rows before imposing full vertex coverage or projecting to root bags.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_width_holes_replay import adjacency
from jump_width_loads_replay import below, first_pair
from jump_width_profiles_replay import bits, subsets, typical


def raw_words(k, bound):
    for length in range(1, bound+1):
        yield from product(range(k+1), repeat=length)


def check_directory():
    for k in range(4):
        layer = [()]
        directory = []
        for _ in range(2*k+1):
            layer = [(x,) + w for w in layer for x in range(k+1)
                     if first_pair((x,) + w) == (x,) + w]
            directory.extend(layer)
        # Exhaustive enumeration uses a different shortening procedure
        # and includes one more length to check the stopping point.
        scanned = 0
        expected = set()
        for w in raw_words(k, 2*k+2):
            scanned += 1
            if typical(w) == w:
                expected.add(w)
        assert len(directory) == len(expected) and set(directory) == expected
        assert max(map(len, expected)) == 2*k+1
        print('maximum load', k, 'scanned', scanned, 'nonempty typical', len(directory))


def shorten(w):
    while (new := first_pair(w)) != w:
        assert len(new) < len(w)
        w = new
    return w


def tables(adj, boundary, cap):
    """Work on all names, collecting admissible child unions per parent."""
    small = [b for b in subsets(sum(adj), 0) if b.bit_count() <= cap]

    @cache
    def sides(bag, rows):
        return {seen for root, seen in rows if not bag & seen & ~root
                and all(not adj[x] & ~seen for x in bits(seen & ~bag))}

    def combine(options, left, right):
        return frozenset((b, b | a | c) for b in options
                         for a in sides(b, left) for c in sides(b, right)
                         if not a & c & ~b)

    def close(rows, step):
        while True:
            enlarged = rows | step(rows)
            assert len(enlarged) <= 3**len(adj)
            if enlarged == rows:
                return rows
            rows = enlarged

    hidden = close(frozenset((b, b) for b in small), lambda r: combine(small, r, r))

    def hang(rows):
        return frozenset((b, seen | extra) for b, seen in rows for extra in sides(b, hidden)
                         if not (seen | boundary) & extra & ~b)

    @cache
    def choices(mask, load):
        return [b for b in small if b & boundary == mask and (b & ~boundary).bit_count() <= load]

    @cache
    def tip(mask, load):
        return close(frozenset((b, b) for b in choices(mask, load)), hang)

    pad = tip(0, 0)

    @cache
    def entry(mask, load, left, right):
        opts = choices(mask, load)
        start = close(combine(opts, left, right), hang)
        return close(start, lambda rows: close(combine(opts, rows, pad), hang))

    def segment(mask, w, left, right):
        rows = entry(mask, w[-1], left, right)
        for load in reversed(w[:-1]):
            rows = entry(mask, load, rows, pad)
        return rows

    return tip, segment


def check_rows():
    words = list(raw_words(2, 4))
    reduced = {w: shorten(w) for w in words}
    pair_words = list(raw_words(2, 3))
    comparable = [(a, b) for a, b in product(pair_words, repeat=2) if below(a, b)]
    stats = Counter()
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            adj = adjacency(n, [e for i, e in enumerate(pairs) if code >> i & 1])
            stats['graphs'] += 1
            for size in range(max(0, n-2), min(n, 2)+1):
                boundary = (1 << size)-1
                for cap in (1, 2, 3):
                    tip, segment = tables(adj, boundary, cap)
                    stats['nontrivial padding'] += int(len(tip(0, 0)) > 1)
                    masks = list(subsets(boundary, 0))
                    for mask, a, b in product(masks, repeat=3):
                        if mask | a | b != boundary:
                            continue
                        left, right = tip(a, 0), tip(b, 1)
                        stats['forks'] += 1
                        rows = {w: segment(mask, w, left, right) for w in words}
                        for w, result in rows.items():
                            assert rows[reduced[w]] == result
                            stats['words'] += 1
                            stats['shortened'] += int(reduced[w] != w)
                            stats['empty'] += int(not result)
                            stats['partial only'] += int(bool(result) and
                                                         all(s != sum(adj) for _, s in result))
                            stats['accepted'] += int(any(s == sum(adj) for _, s in result))
                        stats['inclusions'] += len(comparable)
                        strict = 0
                        for a1, b1 in comparable:
                            assert rows[a1] <= rows[b1]
                            strict += int(rows[a1] != rows[b1])
                        stats['strict'] += strict
    assert all(stats[key] for key in ('empty', 'partial only', 'accepted', 'shortened',
                                      'strict', 'nontrivial padding'))
    print('constant masks', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check_directory()
    check_rows()
