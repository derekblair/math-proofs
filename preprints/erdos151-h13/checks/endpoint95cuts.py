"""Replay the two sets of tables of §730 and index four-mark placements.

For generation, supply replay74 and redirect stdout to private scratch.
The profile check reads that stream and the 396 tables of §657.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import vertices
from placements93 import FAMILY, Replay, build, canonical_order, departures, small_inputs


def generate(engine):
    floors = dict(enumerate([14, 24, 30, 37, 44, 51, 57, 66], 16))
    for e, b in [(56, 94), (57, 96)]:
        targets = set()
        count = 0
        for q, c in sorted(departures(24, e, 6, 4, b, floors)):
            d = 23-q
            for g in small_inputs(q, c):
                assert len(g) == q and sum(x.bit_count() for x in g) == 2*c
                for rows in engine.lists(g, 6, d, e-c-d):
                    targets.add(canonical_order(build(g, rows))[0])
                    count += 1
        assert (count, len(targets)) == {56: (1192, 51), 57: (84585, 3419)}[e]
        for g in sorted(targets):
            print(e, *g)


def placements(g):
    """Four independent marks, four blanks, at least twelve private vertices.

    The number of neighbors hit twice or more only increases. All orders
    on tied groups are retained, so restricting to sorted groups is safe.
    """
    n = len(g)
    full = (1 << n)-1

    def visit(rows, left, union, twice, marks):
        if len(rows) == 4:
            if union.bit_count() != n-8:
                return
            blanks = full ^ union ^ marks
            assert blanks.bit_count() == 4
            d = sum((g[j] & blanks).bit_count() for j in vertices(blanks))//2
            for order in permutations(rows):
                groups = tuple((r & ~twice).bit_count() for r in order)
                if groups != tuple(sorted(groups)):
                    continue
                labels = tuple(sorted(sum(1 << j for j, r in enumerate(order) if r >> i & 1)
                                      for i in vertices(twice)))
                yield groups, labels, d
            return
        while left.bit_count() >= 4-len(rows):
            bit = left & -left
            left ^= bit
            row = g[bit.bit_length()-1]
            new = twice | (union & row)
            if new.bit_count() <= n-20 and (union | row).bit_count() <= n-8:
                yield from visit(rows+(row,), left & ~row, union | row, new, marks | bit)

    yield from visit((), full, 0, 0, 0)


def tables(path):
    data = Path(path).read_bytes()
    assert sha256(data).hexdigest() == '692bbf18c5101998f4c6930dc722cac9fc45278bc913acdbce4c4a72f7db94c4'
    for line in data.splitlines():
        e, *g = map(int, line.split())
        yield 24, e, g
    count = 0
    for source in sorted(FAMILY.glob('RamseyLocal65Spoke[0-9]*.lean')):
        for i, raw in re.findall(r'def outer(\d+) : Good NoSeven :=\s*⟨\[([\d, ]+)\]',
                                 source.read_text()):
            assert int(i) == count
            yield 25, 65, tuple(map(int, raw.split(',')))
            count += 1


def index(path):
    found = defaultdict(set)
    counts = Counter()
    for n, e, g in tables(path):
        assert len(g) == n and sum(x.bit_count() for x in g) == 2*e
        found[n, e].update(placements(g))
        counts[n, e] += 1
    assert counts == {(24, 56): 51, (24, 57): 3419, (25, 65): 396}
    assert {k: len(v) for k, v in found.items()} == {(24, 56): 3, (24, 57): 391, (25, 65): 90}
    print('order, edges, tables, keys')
    for k in sorted(counts):
        print(*k, counts[k], len(found[k]), flush=True)
    return found


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    with Replay(sys.argv[1]) as engine:
        generate(engine)
