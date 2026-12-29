"""Four blanks, 40 incidences and 23 or 24 private vertices at 131 edges.

The table inputs use the covers at 25/65 and 25/66 and the seven-row
screen of §§720–721. Use decode65.py, decode66.py and seven66.py to
replay those steps separately.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut65 import FAMILY
from five_load import BITS, MARKS, profiles
from five_rows import graphs, hits
from private_rows import PAIRS, compatible, distributions


def placed(graph):
    """Four independent marks. Drop only impossible partial placements."""
    def visit(left, rows, covered, twice):
        if len(rows) == 4:
            return covered.bit_count() == 17  # Four marks, four blanks.
        while left.bit_count() >= 4-len(rows):
            bit = left & -left
            left ^= bit
            row = graph[bit.bit_length()-1]
            new = twice | (row & covered)
            # At least fifteen private vertices. Earlier private counts
            # can only decrease, and at most one can end below four.
            if new.bit_count() > 2:
                continue
            selected = rows+(row,)
            counts = [(r & ~new).bit_count() for r in selected]
            if min(counts) < 3 or counts.count(3) > 1:
                continue
            if (row | covered).bit_count()+3*(4-len(selected)) > 17:
                continue
            if visit(left & ~row, selected, covered | row, new):
                return True
        return False

    return visit((1 << 25)-1, (), 0, 0)


def tables():
    control = [0]*25
    for a in range(4):
        for j in list(range(4+4*a, 8+4*a))+[20]:
            control[a] |= 1 << j
            control[j] |= 1 << a
    assert placed(control)
    for e, name, selected in [(65, 'outer', set(range(396))), (66, 'table', {19166, 19167})]:
        found = set()
        for path in sorted(FAMILY.glob(f'RamseyLocal{e}Spoke[0-9]*.lean')):
            for ix, raw in re.findall(r'def '+name+r'(\d+) : Good \w+ :=\s*⟨\[([\d, ]+)\]',
                                      path.read_text()):
                if int(ix) in selected:
                    graph = tuple(map(int, raw.split(',')))
                    assert len(graph) == 25 and sum(m.bit_count() for m in graph) == 2*e
                    assert not placed(graph), (e, ix)
                    found.add(int(ix))
        assert found == selected
        print('25 vertices', e, 'edges', len(found), 'tables, no placement')


def minima(groups, rows):
    lengths = [groups[a]+len(rows[a]) for a in MARKS]
    assert min(lengths) >= 6 and max(lengths) <= 8 and sum(lengths) == 40
    result = {}
    for a, b in PAIRS:
        n = 38-groups[a]-groups[b]-len(rows[a] | rows[b])
        if n > 28:
            return None
        assert n >= 22
        first = min(lengths[a], lengths[b])
        floor = (42, 49, 56, 66, 74, 84, 93)[n-22]
        if first == 6:
            floor += {25: 1, 26: 2}.get(n, 0)
        if first == 8 and n == 26:
            floor -= 1
        # Restored edges are 171 - 9|U| + M and n = 38 - |U|.
        result[a, b] = result[b, a] = floor + 171 - 9*n
    return result


def search(p):
    groups = (p-20, 4, 4, 4, 4, 4)
    sizes = (3,)*(p-20)+(2,)*(50-2*p)
    z = range(len(sizes))
    weights = tuple(i-1 for i in sizes)
    degrees = tuple(9-i for i in sizes)
    assert p+sum(sizes) == 40 and (p+4)*8+sum(degrees) == 262
    stats = Counter()
    for labels in profiles(groups, sizes):
        stats['profiles'] += 1
        if any(all(m & other for other in labels) for m in labels):
            continue
        stats['disjoint'] += 1
        rows = [{i for i in z if a in BITS[labels[i]]} for a in MARKS]
        mins = minima(groups, rows)
        if mins is None:
            continue
        need = 131+sum(mins[q] for q in PAIRS)-8*p-sum(i*d for i, d in zip(sizes, degrees))
        # A repeated triple leaves cap four on its private groups
        # and blanks missed by both copies, hence at most 13 vertices.
        repeated = [(i, j, 4+sum(groups[a] for a in BITS[labels[i]])-13)
                    for i, j in combinations(z, 2) if labels[i] == labels[j]]
        assert all(sizes[i] == 3 for i, _, _ in repeated)
        for adj, H in graphs(labels, weights, need-4):
            if not all(adj):
                continue
            stats['graphs'] += 1
            for h in hits(weights, H+4-need):
                if any(h[i]+h[j] < debt for i, j, debt in repeated):
                    continue
                cost = sum(w*u for w, u in zip(weights, h))
                for d in range(max(1, need-H+cost), 5):
                    stats['choices'] += 1
                    surplus = H+d-cost-need
                    amount = []
                    for a in MARKS:
                        base = 8*groups[a]+sum(degrees[j]-h[j]+sum(weights[k] for k in adj[j])
                                               for j in rows[a])
                        base -= sum(mins[a, b] for b in MARKS if b != a)
                        low = sum(weights[j] for j in z if j not in rows[a] and not adj[j] & rows[a])
                        amount.append(max(4*(groups[a] == 4), 4-sum(h[j] for j in rows[a]),
                                          base+low-surplus))
                    for c in distributions(amount, 32-2*d-sum(h)):
                        stats['assignments'] += 1
                        assert not compatible(groups, labels, rows, adj, degrees, d, h, c, mins, surplus)
    counts = tuple(stats[k] for k in ('profiles', 'disjoint', 'graphs', 'choices', 'assignments'))
    print(p, *counts)
    assert counts == {23: (5857, 3248, 87, 33, 47), 24: (2202, 394, 1, 0, 0)}[p]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    tables()
    print('private, profiles, disjoint, graphs, blank choices, private assignments')
    search(23)
    search(24)
    print('No compatible private rows in either case at 131 edges.')
