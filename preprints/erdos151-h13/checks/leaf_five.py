"""Replay the exclusion of five excess marks at the 126-edge floor.

Search multisets of neighborhoods of the sevens, without assuming the
union estimates or the attachment of the sixth six from the manuscript.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from opposite_limits import current as before
from triple_partitions import external_pass


def overlaps():
    # Three pair-only regions followed by the common region.
    counts = Counter()
    for a, b, c, d in product(range(3), repeat=4):
        if max(a, b, c)+d > 2:
            continue
        if any(p+d == 2 and a+b+c-p+d > 1 for p in (a, b, c)):
            continue
        counts[18-a-b-c-2*d] += 1
    assert counts == {15: 10, 16: 7, 17: 3, 18: 1}
    print('distinct neighbors and number of overlap patterns', sorted(counts.items()))


def profiles(vertices, adj, count, exact):
    """Multisets of rows, one row per seven, including empty rows.

    Fix the number of seven-neighbors of each six. In order of the
    sixes, add all rows whose least element is the current six.
    """
    k = [len(a) for a in adj]
    orders = [range(6-2*d, 7-2*d if exact else 7-d) for d in k]
    options = [[] for _ in vertices]
    for size in range(1, 3 if exact else 4):
        for row in combinations(vertices, size):
            if all(not adj[v].intersection(row) for v in row):
                options[row[0]].append(frozenset(row))

    def assign(i, left, rows):
        if i == len(vertices):
            yield rows + (frozenset(),)*(count-len(rows))
            return
        if max(left[i:]) > count-len(rows):
            return
        available = [r for r in options[i] if all(left[v] for v in r)]
        for group in combinations_with_replacement(available, left[i]):
            new = list(left)
            for r in group:
                for v in r:
                    new[v] -= 1
            if min(new) >= 0:
                yield from assign(i+1, new, rows+group)

    for degrees in product(*orders):
        # For five sixes the three units of slack include each
        # contact above the floor. For six sixes there is no slack.
        if sum(degrees) > sum(6-2*d for d in k)+(0 if exact else 3):
            continue
        for rows in assign(0, degrees, ()):
            yield degrees, rows


def obstruction(adj, rows):
    # Any neighbor of b in T has label complementary to b's.
    # Count sevens touching those neighbors. Sevens sharing a
    # neighbor cannot meet. A seven touching two sixes cannot
    # meet any seven in the equality case.
    for b in range(5):
        side = adj[b].intersection(range(5))
        candidates = [r for r in rows if r & side and b not in r]
        for chosen in combinations(candidates, 6):
            if all(r & s or max(len(r), len(s)) == 2 for r, s in combinations(chosen, 2)):
                return b
    return None


def search():
    totals = Counter()
    survivors = []
    for edges in [((0, 1), (1, 2), (3, 4)), ((0, 1), (1, 2), (2, 3))]:
        name = '3+2' if (3, 4) in edges else '4+1'
        for extra in [()] + list(combinations(range(5), 3)):
            if any(x in extra and y in extra for x, y in edges):
                continue
            n = 6 if extra else 5
            vertices = range(n)
            adj = [set() for _ in vertices]
            for x, y in edges + tuple((v, 5) for v in extra):
                adj[x].add(y)
                adj[y].add(x)
            independent = [frozenset(c) for c in combinations(vertices, 3)
                           if not any(adj[v].intersection(c) for v in c)]
            six_hits = {c: len(set.union(*(adj[v] for v in c))) for c in independent}
            counts = Counter()
            for degrees, rows in profiles(vertices, adj, 20-2*n, bool(extra)):
                counts['lists'] += 1
                # Include every available eight-contact, even when
                # several contacts could go to the same eight.
                eights = [6-len(adj[v])-degrees[v] for v in vertices]
                if any(six_hits[c]+sum(bool(r & c) for r in rows)
                       + sum(eights[v] for v in c) < 15 for c in independent):
                    continue
                counts['reach'] += 1
                assert extra
                center = obstruction(adj, rows)
                assert center is not None
                survivors.append((name, extra, center))
            totals.update(counts)
            print(name, extra, counts['lists'], counts['reach'])
    assert totals == dict(lists=37224, reach=2)
    assert survivors == [('4+1', (0, 2, 4), 2), ('4+1', (1, 3, 4), 1)]
    print('multisets, reaching fifteen', totals['lists'], totals['reach'])
    print('forced independent sevens by attachment and middle', Counter(survivors))


def current(e):
    for t, p, s in before(e):
        if e != 126 or s+2*t+p <= 72:
            yield t, p, s


def census():
    intervals = [(43, 44), (41, 44), (41, 44), (41, 43), (41, 42)]
    removed = {(t, 73-2*t-s, s) for t, (lo, hi) in enumerate(intervals, 3)
               for s in range(lo, hi+1)}
    assert len(removed) == 15 and all(map(external_pass, removed))
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == (removed if e == 126 else set())
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
    assert source == [313, 369, 293, 194, 91] and sum(source) == 1260
    assert external == [312, 367, 291, 193, 91] and sum(external) == 1254
    print('removed', sorted(removed))
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    overlaps()
    search()
    census()
