"""One or two rows of size six at (t,s)=(3,41), p=21 or 22.

Use the external placement bounds of endpoint100.py and triples100.py.
Both profiles remain open.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from five_load import MARKS, profiles
from private_rows import PAIRS


def check(g, labels, p, counts):
    z = range(len(labels))
    q = [m.bit_count()-1 for m in labels]
    rows = [{i for i in z if labels[i] >> a & 1} for a in MARKS]
    lengths = [g[a]+len(rows[a]) for a in MARKS]
    assert sum(lengths) == 41 and 6 <= min(lengths) <= max(lengths) <= 8
    gain = [0]*6
    for a, b in PAIRS:
        n = 38-lengths[a]-lengths[b]+len(rows[a] & rows[b])
        if n > 28:
            return
        first = min(lengths[a], lengths[b])
        f = (4, 2, 2, 1+(first == 6), 2*(first == 6)-(first == 8), 1, 1)[n-22]
        gain[a] += f
        gain[b] += f
    counts['order'] += 1
    high = [sum(q[j] for j in z if not labels[i] & labels[j]) for i in z]
    if min(high) == 0:
        return
    low = [53+gain[a]-8*lengths[a]+sum(q[i] for i in rows[a])-2*g[a] for a in MARKS]
    six = [a for a in MARKS if lengths[a] == 6]
    for size in range(1, len(six)+1):
        for subset in combinations(six, size):
            # Subtract one copy of each load from the row sums. On a
            # negative coefficient use the required positive neighbor.
            times = [sum(i in rows[a] for a in subset) for i in z]
            bound = 22-4*(p-21)+sum((r-1)*h if r else -1
                                    for r, h in zip(times, high, strict=True))
            if sum(low[a] for a in subset) > bound:
                return
    assert 1 <= len(six) <= 2 and all(rows[a] & rows[b] for a, b in combinations(six, 2))
    counts[len(six)] += 1


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    print('private, inventories, after order cutoff, one six, two linked sixes')
    for p, expected in ((21, (2450, 2450, 245, 324)), (22, (3483, 3482, 324, 174))):
        sizes = (3,)*(p-21)+(2,)*(52-2*p)
        assert len(sizes)+p == 31 and sum(sizes)+p == 41
        stats = Counter()
        for groups in combinations_with_replacement(range(5), 6):
            if sum(groups) == p:
                for inventory in profiles(groups, sizes):
                    stats['all'] += 1
                    check(groups, inventory, p, stats)
        values = stats['all'], stats['order'], stats[1], stats[2]
        print(p, *values)
        assert values == expected
