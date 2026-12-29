"""Project every candidate inventory at four blanks and p=20,21,22.

Pass the table stream from endpoint95cuts.py. Run endpoint95.py and
endpoint95last.py for the two separate checks on tables with 66 edges.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from endpoint95cuts import index
from five_load import MARKS, profiles
from five_rows import graphs
from private_rows import PAIRS


def project(groups, labels, a, b):
    """Removing two marks removes every vertex with either mark."""
    kept = [j for j in MARKS if j not in (a, b)]
    private = tuple(groups[j] for j in kept)
    removed = (1 << a) | (1 << b)
    tags = tuple(sorted(sum(1 << i for i, j in enumerate(kept) if m >> j & 1)
                        for m in labels if not m & removed))
    return private, tags


def costs(groups, labels, sizes, tables):
    """For each blank edge count d, return the least possible H
    and the numbers of doubles required on cuts tight at 25/66.
    """
    lengths = [groups[a]+sum(m >> a & 1 for m in labels) for a in MARKS]
    assert min(lengths) >= 6 and max(lengths) <= 8 and sum(lengths) == 40
    # H + d - sum(w h) >= N as in §746. Each blank has a
    # positive neighbor by §759, so sum(w h) >= 4.
    base = 131-8*sum(groups)-sum(i*(9-i) for i in sizes)
    lower = {d: base+4-d for d in range(1, 5)}
    tight = {d: [] for d in lower}
    for a, b in PAIRS:
        private, tags = project(groups, labels, a, b)
        n = 8+sum(private)+len(tags)
        first = min(lengths[a], lengths[b])
        if n > 28:
            return
        assert n >= 22
        for d in lower:
            floor = (42, 49, 56, 65, 74, 84, 93)[n-22]
            key = private, tags, d
            if n == 24:
                while floor < 58 and key not in tables[24, floor]:
                    floor += 1
            if n == 25:
                if first == 6:
                    floor = 67  # endpoint95.py and §§720–721
                elif key not in tables[25, 65]:
                    floor = 66
                    tight[d].append(len(tags))
            if n == 26:
                floor = {6: 76, 7: 74, 8: 73}[first]
            lower[d] += floor + 171 - 9*n
    return lower, tight


def search(p, tables):
    stats = Counter()
    for sizes in combinations_with_replacement((4, 3, 2), 30-p):
        if sum(sizes) != 40-p:
            continue
        weights = tuple(i-1 for i in sizes)
        assert sum(weights) == 10 and 8*(p+4)+sum(9-i for i in sizes) == 262
        for groups in combinations_with_replacement(range(5), 6):
            if sum(groups) != p:
                continue
            for labels in profiles(groups, sizes):
                stats['labels'] += 1
                if any(all(m & other for other in labels) for m in labels):
                    continue
                stats['partners'] += 1
                result = costs(groups, labels, sizes, tables)
                if result is None:
                    continue
                lower, tight = result
                need = min(lower.values())
                total = sum(weights[i]*weights[j] for i, j in combinations(range(len(labels)), 2)
                            if not labels[i] & labels[j])
                if total < need:
                    continue
                stats['weight'] += 1
                for adj, H in graphs(labels, weights, need):
                    if not all(adj):
                        continue
                    stats['graphs'] += 1
                    # Equality forces four blank contacts on all doubles
                    # together, and every pair to attain its floor.
                    assert p == 20 and set(sizes) == {2} and H == need
                    for d in lower:
                        if lower[d] > H:
                            continue
                        stats[d] += 1
                        assert len(tight[d]) >= 3
                        # Both necessary placements fail in endpoint95last.py.
                        assert d == 4 or (d == 2 and 5 in tight[d])
    values = tuple(stats[k] for k in ('labels', 'partners', 'weight', 'graphs', 2, 4))
    print(p, *values, flush=True)
    return values


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    lookup = index(sys.argv[1])
    print('private, labels, partners, weight, graphs, d=2, d=4')
    assert search(20, lookup) == (4761, 4758, 953, 1200, 18, 1200)
    assert search(21, lookup) == (7603, 7263, 40, 0, 0, 0)
    assert search(22, lookup) == (11831, 9433, 0, 0, 0, 0)
