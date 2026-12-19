"""Count the obligations left by Screening.lean. No proof authority.

Read rows.txt on standard input. All counts refer to representative pairs
in file order, before duplicate images under permutations are identified.
"""
import sys
from collections import Counter
from dataclasses import dataclass


def signature(i):
    """Restore both parity bits before counting colours on all five marks."""
    u, v = divmod(i, 16)
    u |= (u.bit_count() % 2) << 4
    v |= (1 - v.bit_count() % 2) << 4
    return ((31 ^ (u | v)).bit_count(), (v & ~u).bit_count(),
            (u & ~v).bit_count(), (u & v).bit_count())


classes = {}
for i in range(256):
    key = signature(i)
    classes[key] = classes.get(key, 0) | (1 << i)
sizes = [u.bit_count() for u in classes.values()]


@dataclass
class Summary:
    size: int
    p: list
    v: list
    colour: list
    low: list

    def rich(self):
        return self.p[0] == 16 or self.v[0] == 16


def read(line):
    *words, cuts = line.split()
    assert len(words) == 4 and len(cuts) == 32
    x = sum(int(w) << (64 * j) for j, w in enumerate(words))
    row = [(x >> (16 * i)) & 65535 for i in range(16)]
    stripe = ((1 << 256) - 1) // 65535
    col = [(x >> i) & stripe for i in range(16)]
    p = sorted((w.bit_count() for w in row), reverse=True)
    v = sorted((w.bit_count() for w in col), reverse=True)
    colour = [(x & mask).bit_count() for mask in classes.values()]
    low = [sum(int(cuts[i]) <= k for i in range(1, 31) if i.bit_count() == d)
           for d in range(1, 5) for k in range(4)]
    return Summary(x.bit_count(), p, v, colour, low)


class Index:
    """For each threshold store a bitmap of rows whose value exceeds it."""
    def __init__(self, values, maximum):
        bins = [bytearray((len(values) + 7) // 8) for _ in range(maximum + 1)]
        for j, value in enumerate(values):
            bins[value][j // 8] |= 1 << (j % 8)
        self.above = [0] * (maximum + 1)
        for i in reversed(range(maximum)):
            self.above[i] = self.above[i + 1] | int.from_bytes(bins[i + 1], 'little')

    def gt(self, threshold):
        return self.above[threshold]


def count(rows):
    length = len(rows)
    size = Index([r.size for r in rows], 256)
    colour = [Index([r.colour[j] for r in rows], n) for j, n in enumerate(sizes)]
    # One binomial coefficient for each (mask size, cost threshold).
    cap = [5] * 4 + [10] * 8 + [5] * 4
    low = [Index([r.low[j] for r in rows], n) for j, n in enumerate(cap)]
    p = [Index([r.p[j] for r in rows], 16) for j in range(16)]
    v = [Index([r.v[j] for r in rows], 16) for j in range(16)]
    rich = p[0].gt(15) | v[0].gt(15)
    counts = Counter()
    for i, a in enumerate(rows):
        # The first seed pair is checked in Register.first_pair.
        candidates = ((1 << length) - (1 << max(1, i))) & ~size.gt(256 - a.size)
        if a.size <= 8:
            candidates &= ~size.gt(247)
        if a.size >= 248:
            candidates &= size.gt(8)
        if not candidates:
            continue
        counts['triangle'] += candidates.bit_count()
        if i == 0:
            counts['leaf joins'] += (candidates & ~rich).bit_count()
            continue
        contact = 0
        if a.rich():
            contact = rich if a.v[0] == 16 else v[0].gt(15)
        for j, n in enumerate(sizes):
            contact |= colour[j].gt(n - a.colour[j])
        # Within a mask size, j ^ 3 pairs budget k with budget 3 - k.
        for j, n in enumerate(cap):
            contact |= low[j ^ 3].gt(n - a.low[j])
        terminal = candidates & ~contact
        counts['terminal'] += terminal.bit_count()
        joins = 0
        if not a.rich():
            thin = candidates & ~rich
            counts['thin'] += thin.bit_count()
            # The heavy-line counts total more than 16 for some k iff
            # two oppositely ranked widths total more than 16.
            full = 0
            for j in range(16):
                full |= v[15 - j].gt(16 - max(a.p[j], a.v[j]))
                full |= p[15 - j].gt(16 - a.v[j])
            joins = thin & ~full
        counts['closure'] += joins.bit_count()
        counts['both'] += (terminal & joins).bit_count()
        counts['union'] += (terminal | joins).bit_count()
    for name, number in counts.items():
        print(name, number, number * (5 if name == 'leaf joins' else 120))
    print('remaining orders', 120 * counts['union'] + 5 * counts['leaf joins'])


if __name__ == '__main__':
    count([read(line) for line in sys.stdin])
