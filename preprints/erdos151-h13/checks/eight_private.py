"""Restrict the two largest private counts at eight blanks in a long layer.

Enumerate only the graph on the blanks and the contacts from a private
group. With sixteen private vertices two groups suffice to forbid
every double. With fifteen, joining the six groups permits at most six.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import graphs
from complementary_triples import CASES
from rounded import after_floor39


def blank_graphs(edges):
    """Enumerate directly, ordering the degree-two vertices first.

    At cap three the nonneighbors of one vertex other than itself have
    cap two and hence order at most five. Degrees are two or three.
    """
    low = 24-2*edges
    targets = [2]*low + [3]*(8-low)
    graph = [0]*8
    fours = [sum(1 << v for v in side) for side in combinations(range(8), 4)]

    def visit(v):
        if v == 8:
            if all(any(mask >> i & 1 and mask & graph[i] for i in range(8)) for mask in fours):
                yield tuple(graph)
            return
        # The edges from v to earlier vertices are fixed. Two future
        # neighbors cannot be joined later because they share v.
        eligible = [u for u in range(v+1, 8) if graph[u].bit_count() < targets[u]
                    and not graph[v] & graph[u]]
        old = graph[v]
        for neighbors in combinations(eligible, targets[v]-old.bit_count()):
            graph[v] = old | sum(1 << u for u in neighbors)
            for u in neighbors:
                graph[u] |= 1 << v
            yield from visit(v+1)
            for u in neighbors:
                graph[u] ^= 1 << v
        graph[v] = old

    return set(visit(0))


def orbit(graph):
    low = [i for i, m in enumerate(graph) if m.bit_count() == 2]
    high = [i for i, m in enumerate(graph) if m.bit_count() == 3]
    for a, b in product(permutations(low), permutations(high)):
        order = a+b
        yield tuple(sum(1 << j for j, u in enumerate(order) if graph[v] >> u & 1)
                    for v in order)


def groups(free, size):
    # Each mask is the neighborhood of one private vertex among the
    # blanks. Add all members missed by a given independent blank set.
    for group in combinations_with_replacement(free, size):
        if all(u.bit_count()+sum(not u & m for m in group) <= 4 for u in free):
            yield group


def costs(group, low):
    return sum(m.bit_count() for m in group), sum((m & low).bit_count() for m in group)


def minima(block, low):
    pairs = {costs(group, low) for group in block}
    return {(c, a) for c, a in pairs
            if all(x > c or y > a or (x, y) == (c, a) for x, y in pairs)}


def independent_five(left, right, free, h):
    # A common blank neighbor forbids an edge across the groups. Find
    # five vertices independent even with all other cross edges present.
    for u in free:
        if u & h:
            continue
        eligible = [m for m in left if not u & m]
        for k in range(len(eligible)+1):
            for part in combinations(eligible, k):
                count = sum(not u & m and all(m & x for x in part) for m in right)
                if u.bit_count()+k+count >= 5:
                    return True
    return False


def ten_edges(blocks, low, free):
    best = [minima(block, low) for block in blocks]
    assert best == [{(0, 0)}, {(0, 0)}, {(3, 2), (4, 0)}, {(7, 5)}, {(12, 8)}]
    for size in (3, 4):
        assert all(sum(m >> i & 1 for m in group) >= size-2 for group in blocks[size]
                   for i in range(8) if low >> i & 1)
    # Each degree-three blank needs a positive neighbor since five
    # private contacts cannot cover six marks. A degree-two blank with
    # a repeated private contact needs one too. A group of four makes
    # this necessary at every degree-two blank.
    for sizes in combinations_with_replacement(range(5), 6):
        if sum(sizes) != 16:
            continue
        if 4 in sizes:
            assert all(sum(c for c, a in choice) > 36 or sum(a for c, a in choice) > 20
                       for choice in product(*(best[g] for g in sizes)))
        elif sizes.count(3) >= 5:
            assert 5*5 > 4*6
        else:
            assert sizes == (2, 2, 3, 3, 3, 3)

    # Every degree-two blank sees each of the four groups of three.
    # Six contacts there leave both small marks uncovered. Thus these
    # groups use exactly five contacts per low blank and a positive
    # neighbor uses the last slot. The small groups cost four each.
    assert 4*5 == 5*low.bit_count()
    assert 4*7+2*4 == 8*8-2*10-8
    forced = [group for size, pair in ((2, (4, 0)), (3, (7, 5)))
              for group in blocks[size] if costs(group, low) == pair]
    assert len(forced) == 9
    assert all(sum(m >> i & 1 for m in group) <= 1 for group in forced
               for i in range(8) if not low >> i & 1)
    # Each blank has exactly one positive neighbor and misses exactly
    # two private groups. A double touching it must use those two marks.
    cases = 0
    for left, right in combinations_with_replacement(forced, 2):
        for h in free:
            if any(h & m for m in left+right):
                continue
            cases += 1
            assert independent_five(left, right, free, h)
    assert cases == 93
    print('forced groups', len(forced), 'incompatible double cases', cases)


def images(graph):
    """Mask permutations from the automorphisms of the blank graph."""
    low = [i for i, m in enumerate(graph) if m.bit_count() == 2]
    high = [i for i, m in enumerate(graph) if m.bit_count() == 3]
    for a, b in product(permutations(low), permutations(high)):
        order = a+b
        if all((graph[i] >> j & 1) == (graph[order[i]] >> order[j] & 1)
               for i, j in combinations(range(8), 2)):
            yield [sum(1 << order[i] for i in range(8) if m >> i & 1) for m in range(256)]


def double_masks(left, right, free):
    # Record all blank sets admitting a forced independent five. An
    # independent six rejects the two groups even without a double.
    bad = []
    for u in free:
        n = u.bit_count()
        a = [m for m in left if not u & m]
        b = [m for m in right if not u & m]
        if n+len(a)+len(b) < 5:
            continue
        largest = max(n+k+sum(all(x & m for x in part) for m in b)
                      for k in range(len(a)+1) for part in combinations(a, k))
        if largest >= 6:
            return None
        if largest == 5:
            bad.append(u)
    return tuple(h for h in free if all(u & h for u in bad))


def profiles(graph, blocks, low, masks):
    # Order the marks by decreasing group size, sorting the masks
    # within each size. Select the least first block among its images.
    options = [sorted(block) for block in blocks]
    symmetries = list(images(graph))
    views = {group: [tuple(sorted(p[m] for m in group)) for p in symmetries]
             for block in blocks for group in block}
    degrees = {group: tuple(sum(m >> i & 1 for m in group) for i in range(8))
               for block in blocks for group in block}
    caps = tuple(8-m.bit_count() for m in graph)
    prices = ((1, 0), (0, 1), (1, 1), (1, 2), (2, 1))

    def cost(c, a):
        return tuple(x*c+y*a for x, y in prices)

    charge = {group: cost(*costs(group, low)) for group in degrees}
    minimum = [tuple(map(min, zip(*(charge[g] for g in block)))) for block in blocks]

    def visit(chosen, used, missed, start):
        k = len(chosen)
        # Each missed group needs a positive contact, which covers at
        # most four. A duplicate private contact or only five external
        # slots also requires a positive, even before all groups are fixed.
        spare = tuple(c-u-max((m+3)//4, int(c == 5 or u > k-m))
                      for c, u, m in zip(caps, used, missed))
        if min(spare) < 0:
            return
        if k == 6:
            yield chosen, tuple(c-u for c, u in zip(caps, used))
            return
        budget = cost(sum(spare), sum(v for i, v in enumerate(spare) if low >> i & 1))
        limits = tuple(x-y for x, y in zip(budget, rest[k+1]))
        for j, g in enumerate(options[sizes[k]]):
            if j < start or any(x > y for x, y in zip(charge[g], limits)):
                continue
            inc = degrees[g]
            if any(x > y for x, y in zip(inc, spare)):
                continue
            if any(masks(other, g) is None for other in chosen):
                continue
            more = chosen+(g,)
            if sizes[k] == sizes[0] and (k == 5 or sizes[k+1] != sizes[k]):
                if any(tuple(sorted(tr)) < more for tr in zip(*(views[z] for z in more))):
                    continue
            pos = j if k < 5 and sizes[k] == sizes[k+1] else 0
            yield from visit(more, tuple(u+x for u, x in zip(used, inc)),
                             tuple(m+(x == 0) for m, x in zip(missed, inc)), pos)

    for sizes in combinations_with_replacement(range(4, -1, -1), 6):
        if sum(sizes) != 15 or any(not blocks[g] for g in sizes):
            continue
        rest = [tuple(sum(minimum[g][j] for g in sizes[k:]) for j in range(len(prices)))
                for k in range(7)]
        yield from visit((), (0,)*8, (0,)*8, 0)


def multiplicity(options, size, avoid):
    # With k copies, the two groups and all blanks missed by every
    # copy have cap 5-k. Allow the entire union of possible contacts.
    union = 0
    found = False
    for h in options:
        if not h & avoid:
            found = True
            union |= h
    if not found:
        return 0
    return max(k for k, bound in enumerate((17, 13, 8, 5, 2, 0))
               if 8+size-union.bit_count() <= bound)


def finish_seven(chosen, slots, pairs):
    if len(chosen[-1]) == 1:
        # Seven doubles at the last mark mean that its entire row
        # consists of these doubles together with one private vertex.
        assert all(j == 5 for i, j, _, _ in pairs)
        assert len(chosen[4]) == 2
        assert all(slots[v] == 1 and all(not (m >> v & 1) for m in chosen[4]+chosen[5])
                   for v in range(4))
        # The four blanks need a double on the two smallest groups,
        # distinct since two unique contacts to a single row entry
        # allow an independent nine. Four plus two violate cap five.
        assert 4+2 > 5
        return 'row'
    # Each double needs one of seven slots on three blanks. Equality
    # forces exactly one such contact apiece and repeats a pair. Its
    # two copies together have to hit at least the sum of the group sizes.
    s = (1 << 2) | (1 << 4) | (1 << 7)
    assert sum(slots[v] for v in (2, 4, 7)) == 7 and len(pairs) < 7
    for i, j, opts, size in pairs:
        assert size >= 4 and all(m & s for m in opts)
        one = [m for m in opts if (m & s).bit_count() == 1]
        assert all((m | n).bit_count() < size for m, n in product(one, repeat=2))
    return 'slots'


def bound_doubles(chosen, slots, masks):
    # With a single exterior slot left, a double must cover every mark
    # still missed by the blank. This does not require all slots to fill.
    missed = [sum(1 << a for a, group in enumerate(chosen) if all(not m >> v & 1 for m in group))
              for v in range(8)]
    pairs = []
    for i, j in combinations(range(6), 2):
        marks = (1 << i) | (1 << j)
        forbidden = sum(1 << v for v in range(8)
                        if slots[v] == 0 or (slots[v] == 1 and missed[v] & ~marks))
        options = tuple(h for h in masks(chosen[i], chosen[j]) if not h & forbidden)
        if options:
            pairs.append((i, j, options, len(chosen[i])+len(chosen[j])))
    # Partition the doubles. Ones touching S use one or more available
    # slots in S. Count all remaining doubles on their respective pairs,
    # forbidding S.
    for s in sorted((m for m in range(256) if m.bit_count() <= 2), key=int.bit_count):
        cost = sum(n for v, n in enumerate(slots) if s >> v & 1)
        if cost >= 7:
            continue
        for i, j, opts, size in pairs:
            cost += multiplicity(opts, size, s)
        if cost < 7:
            return str(s.bit_count())
    return finish_seven(chosen, slots, pairs)


def fifteen(graph, blocks, low, free):
    @lru_cache(None)
    def masks(a, b):
        return double_masks(a, b, free)

    counts = Counter()
    for chosen, slots in profiles(graph, blocks, low, masks):
        counts[tuple(map(len, chosen)), bound_doubles(chosen, slots, masks)] += 1
    if low.bit_count() == 4:
        first, second = (3, 3, 3, 2, 2, 2), (3, 3, 3, 3, 2, 1)
        assert counts == {(first, '0'): 22623, (first, '1'): 279, (first, '2'): 7,
                          (first, 'slots'): 2, (second, '0'): 117, (second, 'row'): 31}
    else:
        assert not counts
    print('fifteen private vertices, profiles by group sizes and bound', sorted(counts.items()))


def audit():
    print('blank edges, labeled graphs in degree order, group counts for sizes 0 to 4')
    for edges, orbit_size, counts in [(10, 72, [1, 39, 137, 48, 2]),
                                      (11, 360, [1, 36, 129, 25, 0]),
                                      (12, 2520, [1, 33, 100, 0, 0])]:
        graph, = graphs(3, 8, edges)
        direct = blank_graphs(edges)
        assert len(direct) == orbit_size and direct == set(orbit(graph))
        free = [u for u in range(256) if all(not u & graph[i] for i in range(8) if u >> i & 1)]
        low = sum(1 << i for i, m in enumerate(graph) if m.bit_count() == 2)
        assert low == (1 << (24-2*edges))-1
        print('blank graph in mask order', graph)
        blocks = [list(groups(free, g)) for g in range(5)]
        assert list(map(len, blocks)) == counts
        print(edges, len(direct), counts)
        fifteen(graph, blocks, low, free)
        if edges == 12:
            assert not blocks[3] and not blocks[4] and 6*2 < 16
        elif edges == 11:
            # Four groups of three exhaust all exterior slots on the
            # low blanks without covering either remaining mark.
            assert not blocks[4] and low.bit_count() == 2
            assert all(costs(group, low)[1] >= 3 for group in blocks[3])
            assert 3*3+3*2 < 16 and 4*3 == 2*6
        else:
            ten_edges(blocks, low, free)


def census():
    counts, more, before, after = [], [], [], []
    overlap = set()
    for e in range(126, 131):
        rows = {(t, p, s) for t, p, s in after_floor39(e)
                if e != 126 or s+2*t+p <= 76}
        extreme = {(t, p, s) for t, p, s in rows if s+2*t+p-68 == CASES.get(e)}
        candidates = {(t, p, s) for t, p, s in rows if t == 8 and p == 16}
        assert all(p <= 16 for t, p, s in rows if t == 8)
        # Without doubles all ten larger labels have size at least three.
        assert all(s < 16+3*(34-8-16) for t, p, s in candidates)
        counts.append(len(candidates))
        # At most six doubles among eleven larger labels.
        few = {(t, p, s) for t, p, s in rows if t == 8 and p == 15 and s < 15+3*(34-8-15)-6}
        more.append(len(few))
        overlap.update((e, *r) for r in extreme & (candidates | few))
        before.append(len(rows-extreme))
        after.append(len(rows-extreme-candidates-few))
    assert counts == [5, 5, 3, 1, 0]
    assert more == [2, 2, 2, 1, 0]
    assert overlap == {(126, 8, 16, 44)}
    assert before == [461, 430, 326, 210, 99] and sum(before) == 1526
    assert after == [455, 423, 321, 208, 99] and sum(after) == 1506
    print('excluded at 126 through 130 edges, sixteen and fifteen private', counts, more)
    print('overlap with extreme cases', sorted(overlap))
    print('before', before, sum(before), 'after', after, sum(after))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    audit()
    census()
