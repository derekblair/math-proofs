"""Check private group costs and the long-row census of §§330–341."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from count_triples import triples
from eight_private import blank_graphs, costs, groups, orbit
from rounded import after_floor39
from six_floor import direct
from triple_partitions import external_pass


def seven():
    marks = frozenset(range(6))
    cuts = [(u, marks-u) for u in map(frozenset, combinations(marks, 3)) if 0 in u]
    copies = [r for r in product(range(8), repeat=4) if sum(r) == 7]
    visits = 0
    for left, right in combinations(cuts, 2):
        sides = left+right
        pairs = [(i, j) for i in (0, 1) for j in (2, 3) if len(sides[i] & sides[j]) == 2]
        assert sorted(i for pair in pairs for i in pair) == list(range(4))
        for counts in copies:
            # Test the union of all copies on each pair, allowing even
            # absent sides and putting the one deficient mark anywhere.
            visits += 1
            for short in marks:
                assert any(4+counts[i]+counts[j] > 3+len(sides[i] | sides[j])
                           and (sides[i] & sides[j])-{short} for i, j in pairs)
    assert visits == 45*120 and 23+3*7 > 36

    tight = []
    cases = 0
    for g, c, x in product(range(5), range(29), range(12, 21, 2)):
        if c < 5*g-10 or (g == 2 and c < 2) or (g == 3 and c == 5 and x < 16):
            continue
        cases += 1
        assert 24*g <= 6*c+x+26
        if 24*g == 6*c+x+26:
            tight.append((g, c, x))
    assert cases == 638 and tight == [(3, 5, 16)]
    assert 24*18 == 6*(8*7-10+26) and 7*(7+3+3-9) > 16+5+5
    print('side multiplicities over all partition pairs', visits, 'group costs', cases, 'tight', tight)


def profiles(options, low):
    """Join the actual pairs of costs, without imposing the linear bound."""
    for sizes in combinations_with_replacement(range(5), 6):
        if sum(sizes) != 16:
            continue
        for payments in product(*(options[g] for g in sizes)):
            c, a = zip(*payments)
            # Every high blank must reserve a neighbor for a missing
            # mark. Reserve one row even on the low blanks.
            if sum(c) > 4*(8-low)+6*low or sum(a)-min(a) > 5*low:
                continue
            # A repeated contact or an entirely missed group forces a
            # nonprivate neighbor at every low blank too.
            assert 4 in sizes or min(a) == 0
            if sum(a) <= 5*low and sum(c) <= 4*(8-low)+5*low:
                yield tuple(zip(sizes, c, a))


def doubles(graph, free, small, large):
    """Test the cut after removing a blank and the independent triples directly."""
    cuts = 0
    for left, right in product(large, repeat=2):
        missed = [i for i in range(8) if all(not (m >> i & 1) for m in left)]
        for v in missed:
            # Allow a hit at v even if v already meets the second group.
            # A second miss loses v and cannot have degree four in the cut.
            w, = (i for i in missed if i != v)
            assert graph[w] >> v & 1
            degree = (graph[w] & ~(1 << v)).bit_count()+sum(m >> w & 1 for m in right)
            assert degree < 4
            cuts += 1
    for group in small:
        # Choose independent high blanks, then add all members missing them.
        assert max(u.bit_count()+sum(not u & m for m in group)
                   for u in free if not u & 15) >= 3
    silent = [(a, b) for (a, c), (b, d) in combinations_with_replacement([(2, 4), (3, 7)], 2)
              if 8+a+b <= 13 and 8*(8+a+b-9) <= 20+c+d]
    assert silent == [(2, 2)]
    assert 5-3 < 16+3*10-43
    assert (len(small), len(large), cuts) == (1, 8, 128)
    print('small and large group patterns', len(small), len(large), 'cuts', cuts)


def eight():
    for edges, order, count in [(10, 72, 227), (11, 360, 191), (12, 2520, 134)]:
        graphs = blank_graphs(edges)
        graph = min(graphs)
        assert len(graphs) == order and graphs == set(orbit(graph))
        low = 24-2*edges
        mask = (1 << low)-1
        if low == 4:
            assert all((m & mask).bit_count() == 1 for m in graph)
        free = [u for u in range(256) if all(not u & graph[i] for i in range(8) if u >> i & 1)]
        options = [set() for _ in range(5)]
        small, large = [], []
        total = 0
        for g in range(5):
            for group in groups(free, g):
                total += 1
                c, a = costs(group, mask)
                options[g].add((c, a))
                hits = [sum(m >> i & 1 for m in group) for i in range(8)]
                assert all(g-2 <= v <= 2 for v in hits[:low])
                assert all(v <= 1 for v in hits[low:])
                if g == 3:
                    assert c >= 7 and a >= low+1 and 2 in hits[:low]
                    missed = [i for i, n in enumerate(hits) if not n]
                    assert all(graph[i] >> j & 1 for i, j in combinations(missed, 2))
                    if c == 7:
                        assert len(missed) >= 2
                if low == 4:
                    if (g, c, a) == (3, 7, 5):
                        large.append(group)
                    if (g, c, a) == (2, 4, 0):
                        small.append(group)
                    if g == 2:
                        assert c >= 3 and (c > 3 or a >= 2)
                        assert a or all(hits[low:])
                    assert 11*g <= 2*c+a+14
                    if 11*g == 2*c+a+14:
                        assert g in (2, 3)
        assert total == count
        result = list(profiles(options, low))
        assert result == ([((2, 4, 0),)*2+((3, 7, 5),)*4] if low == 4 else [])
        print('blank edges', edges, 'ordered graphs', order, 'groups', total, 'profiles', result)
        if result:
            doubles(graph, free, small, large)


def previous(e, t, p, s):
    if not direct(e, t, p, s):
        return False
    if s == 39 and ((e <= 128 and t == 5 and p not in (20, 21)) or (e <= 127 and t == 4 and p > 23)):
        return False
    excess = s+2*t+p-68
    if e == 126 and excess == 7:
        return s == 44 or (t, p, s) == (7, 18, 43)
    return e != 127 or excess != 8


def census():
    before, after, external, overlap = [], [], [], []
    for e, rejected in zip(range(126, 131), [(41, 42), (40, 41, 42, 43), (40, 41, 42), (40,), ()]):
        old = {r for r in triples(e) if previous(e, *r)}
        # Rebuild the new set with the staged filters on the original
        # inventory, independently of the direct formula for the old set.
        new = set()
        for t, p, s in after_floor39(e):
            total = s+2*t+p
            if e <= 128 and total > 75:
                continue
            if e == 126 and (s < 40 or (s == 40 and total > 71)
                             or (total == 75 and (s != 44 or t < 5))):
                continue
            if s == 39 and (t >= 6 or (t == 5 and e <= 128 and not 20 <= p <= 21)
                            or (t == 4 and e <= 127 and p > 23)):
                continue
            if t != 8 or p <= 15:
                new.add((t, p, s))
        removed = {(8, 16, s) for s in rejected}
        if e == 126:
            removed.update({(4, 23, 44), (7, 18, 43)})
            assert {r for r in new if r[2]+2*r[0]+r[1] == 75} == {
                (t, 31-2*t, 44) for t in range(5, 9)}
        assert removed <= old and new == old-removed
        assert {r for r in new if not external_pass(r)} == {(8, 15, s) for s in (40, 41) if (8, 15, s) in new}
        before.append(len(old))
        after.append(len(new))
        external.append(sum(map(external_pass, new)))
        overlap.append(sum(not external_pass(r) for r in removed))
    assert before == [421, 408, 321, 207, 96] and sum(before) == 1453
    assert after == [417, 404, 318, 206, 96] and sum(after) == 1441
    assert external == [415, 402, 316, 205, 96] and sum(external) == 1434
    assert overlap == [2, 4, 3, 1, 0] and sum(overlap) == 10
    print('source', after, sum(after), 'overlap', overlap, 'with external exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    seven()
    eight()
    census()
