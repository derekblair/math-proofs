"""Seven triples, two or four doubles and the long-row census. No Lean input."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from blank_partitions import previous
from count_triples import triples
from rounded import after_floor39
from triple_partitions import external_pass


# Six-bit sets. The complement of a is 63-a.
MARKS, PAIRS, SIDES = ([x for x in range(64) if x.bit_count() == k] for k in (1, 2, 3))


def slots(labels):
    """Private group ceilings from every restricted row, including the full row."""
    return [min([4] + [min(8, 3 + b.bit_count()) -
                       sum(1 for x in labels if x & a and x & b == x)
                       for b in range(64) if a & b]) for a in MARKS]


def budgets():
    comparisons = 0
    for e, s, degree in product(range(126, 131), range(39, 45), (0, 1)):
        # A union of size ten and at most nine edges, disjoint from the
        # neighborhood of a common triple. Allow every split of the spare.
        for used in range(max(0, 258-2*e)+1):
            comparisons += 1
            left = 258-2*e-used
            assert e+s-90+used+9 < 93 or 2*degree+left < 131-e
    for e in range(127, 131):
        assert 14+(132-e) > 272-2*e  # even a single quad
        if e >= 128:
            for i in (2, 3):
                assert 128+i-e+(3-i) > 258-2*e  # a missed positive
    # Check the inequalities against the original deletion floors.
    for d, floor in ((5, 93), (6, 83), (7, 74), (8, 65)):
        for i in range(10-d):
            assert 8*d+floor >= 128+i
            assert 8-d-2*(i == 3) >= (i == 2)
            if i:
                assert d+i+(8-d-2*(i == 3)) >= 9
    print('disjoint budgets', comparisons)


def partitions(items):
    if not items:
        yield ()
        return
    for size in (2, 3):
        for rest in combinations(items[1:], size-1):
            block = (items[0],) + rest
            for more in partitions(tuple(v for v in items if v not in block)):
                yield (block,) + more


def graphs():
    # A partition into at least three blocks with no isolated vertices
    # cannot use a block of size four. Generate every internal edge set.
    count = total = 0
    for blocks in partitions(tuple(range(7))):
        count += 1
        choices = [e for b in blocks for e in combinations(b, 2)]
        for bits in product((0, 1), repeat=len(choices)):
            edges = [e for e, on in zip(choices, bits) if on]
            deg = [sum(v in e for e in edges) for v in range(7)]
            if min(deg) == 0 or any(deg[u] == deg[v] == 2 for u, v in edges):
                continue
            assert sorted(deg) == [1]*6+[2]
            assert sum(deg[u]+deg[v] == 2 for u, v in edges) == 2
            total += 1
    assert (count, total) == (105, 315)
    print('labeled partitions and graphs', count, total)


def forks():
    # Fix the center at 7. Orient the two isolated edges independently.
    # Try all multisets of two doubles, then all possible two-two splits
    # of four doubles on the first edge.
    cases = two = four = 0
    high = 0
    for a, b in product(SIDES, repeat=2):
        if a in (7, 56) or b in (7, 56, a, 63-a):
            continue
        cases += 1
        leaves = (56, 56, a, 63-a, b, 63-b)
        for d, f in combinations_with_replacement(PAIRS, 2):
            if any(x & d and x & f for x in leaves):
                continue
            assert not d & f
            hits = max(sum(not x & z for x in leaves) for z in (d, f))
            assert hits >= 4
            ceiling = sum(slots((7, d, f) + leaves))
            assert ceiling <= 22
            high = max(high, ceiling)
            two += 1
        left = [p for p in PAIRS if not p & a]
        right = [p for p in PAIRS if not p & (63-a)]
        for l, r in product(combinations_with_replacement(left, 2),
                            combinations_with_replacement(right, 2)):
            # Two leaves share the center, so need at least three doubles.
            assert sum(not z & 56 for z in l+r) < 3
            four += 1
    assert cases == 288 and high == 22
    print('fork orientations, two-double fits, maximum private, four-double splits',
          cases, two, high, four)


def missed_triple():
    # Fix x at 7. Its neighbors include every double. All other triples
    # are in two paths. Each pair of leaves needs three distinct doubles.
    tried = fits = one = 0
    for a, b in combinations(SIDES, 2):
        if a in (7, 56) or b in (7, 56, 63-a):
            continue
        for ds in combinations_with_replacement([p for p in PAIRS if not p & 7], 4):
            tried += 1
            if min(sum(d & c == d for d in ds) for c in (a, b)) < 3:
                continue
            labels = ds + (7, a, b, 63-a, 63-a, 63-b, 63-b)
            # The doubles are independent in the neighborhood of x.
            # Their local deletion inequalities require two triple contacts.
            if any(sum(not d & t for t in labels[4:]) < 2 for d in ds):
                one += 1
                continue
            fits += 1
            g = slots(labels)
            # Directly maximize row unions by filling each private group.
            assert any(g[i]+g[j]+sum(bool(x & (u | v)) for x in labels) < 10
                       for (i, u), (j, v) in combinations(enumerate(MARKS), 2))
    assert fits and one
    print('isolated triple, tried, missing second hit, failing restoration', tried, one, fits)


def missed_double():
    # Fix the missed double at 3. It must straddle both partitions, or
    # there is a full two-partition cover. It meets the other doubles.
    tried = fits = high = 0
    for a, b in product(SIDES, repeat=2):
        if a & 3 in (0, 3) or b & 3 in (0, 3) or b in (a, 63-a):
            continue
        for ds in combinations_with_replacement([p for p in PAIRS if not p & 3], 3):
            # On the three-vertex path all three must fit inside the center.
            if any(d & a != d for d in ds):
                continue
            for n in (1, 2, 3):
                tried += 1
                if n != 2 and any(d & (b if n == 1 else 63-b) != d for d in ds):
                    continue
                labels = ds + (3, a, 63-a, 63-a) + (b,)*n + (63-b,)*(4-n)
                ceiling = sum(slots(labels)) + sum(z.bit_count() for z in labels)
                assert ceiling <= 46
                high = max(high, ceiling)
                fits += 1
    assert high == 46
    print('missed double, tried, fits and maximum incidences', tried, fits, high)


def census():
    before, after, external = [], [], []
    for e in range(126, 131):
        old = {(t, p, s) for t, p, s in triples(e) if previous(e, t, p, s)
               and (t != 8 or p <= 15) and (t != 7 or p <= 18)
               and (e != 126 or s+2*t+p <= 74)
               and not (e <= 128 and (t, p, s) == (4, 24, 39))
               and not ((e, s) in ((126, 41), (127, 40)) and 2*t+p > 32)}
        new = set()
        for t, p, s in after_floor39(e):
            total = s+2*t+p
            if e <= 128 and total > (74 if e == 126 else 75):
                continue
            if e == 126 and (s < 40 or (s == 40 and total > 71)):
                continue
            if s == 39 and (t >= 6 or (e <= 128 and
                    ((t == 4 and p > 23) or (t == 5 and p not in (20, 21))))):
                continue
            if (t == 8 and p > 15) or (t == 7 and p > 18):
                continue
            if (e, s) in ((126, 41), (127, 40)) and 2*t+p > 32:
                continue
            if total == 75:
                if e == 127 and t+p <= 23 and s > 46:
                    continue
                if e >= 128 and t+p <= 25 and p > 22:
                    continue
            new.add((t, p, s))
        removed = {127: {(4, 19, 48), (5, 18, 47)}, 128: {(2, 23, 48)}}.get(e, set())
        assert removed <= old and new == old-removed and all(map(external_pass, removed))
        assert {r for r in new if not external_pass(r)} == new & {(8, 15, 40), (8, 15, 41)}
        structural = sum(s+2*t+p == 75 and (e >= 128 or (e == 127 and t+p <= 23))
                         for t, p, s in new)
        assert structural == {127: 3, 128: 14, 129: 4}.get(e, 0)
        before.append(len(old))
        after.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(removed), 'structural restriction', structural)
    assert before == [410, 399, 314, 204, 96] and sum(before) == 1423
    assert after == [410, 397, 313, 204, 96] and sum(after) == 1420
    assert external == [408, 395, 311, 203, 96] and sum(external) == 1413
    print('source', after, sum(after), 'with external exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    budgets()
    graphs()
    forks()
    missed_triple()
    missed_double()
    census()
