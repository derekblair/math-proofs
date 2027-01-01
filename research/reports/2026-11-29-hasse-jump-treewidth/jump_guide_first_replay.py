"""Section 16.2, first guide test on finite undirected graphs.

Compare the original existential search with a ternary colouring of each
mark and a cut off all the marks. For each admissible colouring compare
the minimum affordable cut size with split-vertex flow, and check the
actual cut extracted from the residual network. A cut that overlaps the
deleted colour is charged just once in the original test.
"""

from collections import Counter, deque
from itertools import combinations, product

from jump_guide_search_replay import first_test, separated
from jump_width_holes_replay import adjacency
from jump_width_profiles_replay import bits


def colourings(marks):
    vertices = tuple(bits(marks))
    for assignment in product(range(3), repeat=len(vertices)):
        parts = [0, 0, 0]
        for v, colour in zip(vertices, assignment):
            parts[colour] |= v
        yield tuple(parts)


def cuts(free, budget):
    """All additional cuts, in increasing order of size."""
    vertices = tuple(bits(free))
    for size in range(min(len(vertices), budget) + 1):
        for chosen in combinations(vertices, size):
            yield sum(chosen)


def flow_cut(adj, active, a, b, t, budget, stats):
    """Return a minimum cut or None once budget+1 units have been sent.

    Vertex v has input v and output -v. Use capacity t+1 on all arcs
    except the unit arcs through unprotected vertices.
    """
    source, sink = 0, 1 << len(adj)
    residual = {source: {}, sink: {}}
    for v in bits(active):
        residual[v], residual[-v] = {}, {}

    def arc(x, y, capacity):
        residual[x][y] = capacity
        residual[y][x] = 0

    for v in bits(active):
        arc(v, -v, t+1 if (a | b) & v else 1)
        if a & v:
            arc(source, v, t+1)
        if b & v:
            arc(-v, sink, t+1)
        for w in bits(adj[v] & active):
            arc(-v, w, t+1)

    for value in range(budget+1):
        stats['residual searches'] += 1
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            x = queue.popleft()
            for y, cap in residual[x].items():
                if cap and y not in parent:
                    parent[y] = x
                    queue.append(y)
        if sink not in parent:
            inputs = sum(v for v in bits(active) if v in parent)
            outputs = sum(v for v in bits(active) if -v in parent)
            # Check the high-capacity conditions of Shore separately.
            assert not a & ~inputs and not b & outputs
            assert all(not adj[v] & active & ~inputs for v in bits(outputs))
            cut = inputs & ~outputs
            assert not cut & (a | b)
            assert cut.bit_count() == value
            return cut
        y = sink
        while y != source:
            x = parent[y]
            residual[x][y] -= 1
            residual[y][x] += 1
            y = x
    return None


def check(adj, region, marks, t, stats):
    full = (1 << len(adj)) - 1
    assert not marks & ~region and marks.bit_count() == 4*t+1
    original = first_test(adj, region, marks, t, full)
    if original is not None:
        z, a, b, x = original
        assert z | a | b == marks and not (z & a or z & b or a & b)
        assert max(a.bit_count(), b.bit_count()) <= 3*t and not x & (a | b)
        assert (z | x).bit_count() <= t
        # Remove both redundant deleted marks and names outside the region.
        extra = x & region & ~marks
        assert (z | x) & region == z | extra
        assert z.bit_count() + extra.bit_count() <= t
        assert separated(adj, region & ~(z | extra), a, b)
        if z & x:
            stats['overlap witnesses'] += 1
        if x & ~region:
            stats['outside witnesses'] += 1

    success = False
    guesses = trials = 0
    before = stats['residual searches']
    for z, a, b in colourings(marks):
        guesses += 1
        budget = t - z.bit_count()
        if budget < 0 or max(a.bit_count(), b.bit_count()) > 3*t:
            continue
        active = region & ~z
        minimum = None
        for cut in cuts(region & ~marks, budget):
            stats['cuts'] += 1
            if separated(adj, active & ~cut, a, b) and minimum is None:
                minimum = cut.bit_count()
        trials += budget+1
        result = flow_cut(adj, active, a, b, t, budget, stats)
        stats['flows'] += 1
        if result is None:
            assert minimum is None
            continue
        assert not result & ~(region & ~marks)
        assert result.bit_count() == minimum <= budget
        assert separated(adj, active & ~result, a, b)
        stats[f'minimum {minimum}'] += 1
        success = True
    assert guesses == 3**marks.bit_count()
    assert stats['residual searches'] - before <= trials <= guesses * (t+1)
    stats['trial budget'] += trials
    assert success == (original is not None)
    stats['colourings'] += guesses
    stats['instances'] += 1
    stats['accepted' if success else 'rejected'] += 1
    return success


def main():
    stats = Counter()
    for n in range(1, 6):
        full = (1 << n) - 1
        edges = list(combinations(range(n), 2))
        for code in range(1 << len(edges)):
            adj = adjacency(n, [e for i, e in enumerate(edges) if code >> i & 1])
            for mark in bits(full):
                assert not check(adj, full, mark, 0, stats)
            if n == 5:
                check(adj, full, full, 1, stats)
    assert stats['accepted'] and stats['overlap witnesses']
    print('labelled graphs through five vertices', dict(sorted(stats.items())))

    stats = Counter()
    # Five marks around a common unmarked centre. A second centre blocks
    # every affordable cut until excluded by the induced region.
    stars = adjacency(7, product(range(5), (5, 6)))
    assert not check(stars, 127, 31, 1, stats)
    assert check(stars, 63, 31, 1, stats)
    assert check(stars, 95, 31, 1, stats)
    assert check(stars, 31, 31, 1, stats)
    # Two unmarked centres now fit. A third makes every colouring fail.
    triple = adjacency(12, product(range(9), (9, 10, 11)))
    assert check(triple, 2047, 511, 2, stats)
    assert not check(triple, 4095, 511, 2, stats)
    assert stats['minimum 1'] and stats['minimum 2'] and stats['outside witnesses']
    print('induced regions and budget controls', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
