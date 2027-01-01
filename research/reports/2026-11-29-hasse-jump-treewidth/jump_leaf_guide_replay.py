"""Keep guide forks and replace every tip by a reconstructed decomposition.

Enumerate connected placements of the names, then every graph covered
by those placements. Compare with elimination on the graph completed at
the forks. The oracle never sees a hidden table or a reconstructed tree.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_width_completion_replay import exact_width
from jump_width_profiles_replay import bits, subsets


# A tree is (bag,) or (bag, left, right). Edges have exactly two bits.
def pairs(bag):
    return frozenset(x | y for x, y in combinations(bits(bag), 2))


@cache
def width(n, edges):
    return exact_width(n, [tuple(v.bit_length()-1 for v in bits(e)) for e in edges])


def check(tree, vertices, edges, cap, guide=None):
    """Check all positions, using unique highest occurrences for connectivity."""
    starts = 0
    bags = []

    def visit(t, parent, old):
        nonlocal starts
        b = t[0]
        assert len(t) in (1, 3) and b.bit_count() <= cap
        new = b & ~parent
        assert not starts & new
        starts |= new
        bags.append(b)
        fixed = old is not None and len(old) == 3
        if fixed:
            assert len(t) == 3 and old[0] == b
        live = b
        for i in range(1, len(t)):
            live |= visit(t[i], b, old[i] if fixed else None)
        if old is not None and not fixed:
            assert live == old[0] and not parent & live & ~b
        return live

    assert visit(tree, 0, guide) == starts == vertices
    assert all(any(e & b == e for b in bags) for e in edges)


def row_key(row):
    # Sorted one-bit names have the same order as their vertex indices.
    return tuple(bits(row[0])), tuple(bits(row[1]))


def allows(local, parent, bag, seen):
    return (not parent & seen & ~bag
            and not any(e & seen & ~parent and e & ~seen for e in local))


@cache
def hidden(u, local, cap):
    """Replay Book.keep and Book.back, retaining the first tree for each row."""
    small = [b for b in subsets(u, 0) if b.bit_count() <= cap]
    table = {(b, b): (b,) for b in small}

    while True:
        previous = sorted(table, key=row_key)
        fresh = {}
        for b in small:
            choices = [v for v in previous if allows(local, b, *v)]
            # The lexicographically first pair picks the least viable left
            # row followed by the least right row compatible with that left.
            for l, r in product(choices, repeat=2):
                if l[1] & r[1] & ~b:
                    continue
                v = b, b | l[1] | r[1]
                if v not in table and v not in fresh:
                    fresh[v] = b, table[l], table[r]
        if not fresh:
            break
        table.update(fresh)
        assert len(table) <= 3**u.bit_count()

    for (b, seen), tree in table.items():
        assert tree[0] == b
        check(tree, seen, [e for e in local if e & seen & ~b], cap)
    return {v: table[v] for v in previous}


@cache
def roots(u, local, cap):
    return [(b, t) for (b, seen), t in hidden(u, local, cap).items() if seen == u]


def fix(guide, edges, cap, parent=0):
    b = guide[0]
    if len(guide) == 1:
        local = frozenset(e for e in edges if e & b == e)
        return next((t for root, t in roots(b, local, cap) if not b & parent & ~root), None)
    if b.bit_count() > cap:
        return None
    left = fix(guide[1], edges, cap, b)
    right = fix(guide[2], edges, cap, b)
    if left is not None and right is not None:
        return b, left, right
    return None


def guides(n, parents):
    """Choose a nonempty connected set of positions independently per name."""
    children = [[i for i, p in enumerate(parents) if p == j] for j in range(len(parents))]
    placements = []
    for mask in range(1, 1 << len(parents)):
        # A nonempty induced forest is connected iff it has one fewer edge
        # than vertices. This uses no guide or row transition.
        count = sum(1 for i, p in enumerate(parents) if p >= 0 and mask >> i & mask >> p & 1)
        if count == mask.bit_count()-1:
            placements.append(mask)

    def build(i):
        return (bags[i],) + tuple(build(j) for j in children[i])

    for positions in product(placements, repeat=n):
        bags = [sum(1 << x for x, m in enumerate(positions) if m >> i & 1)
                for i in range(len(parents))]
        possible = frozenset().union(*(pairs(b) for b in bags))
        fill = frozenset().union(*(pairs(b) for b, kids in zip(bags, children) if kids))
        yield build(0), possible, fill


def replay(parents, limit):
    stats = Counter()
    for n in range(limit+1):
        vertices = (1 << n)-1
        for guide, possible, fill in guides(n, parents):
            stats['guides'] += 1
            check(guide, vertices, possible, n)
            for size in range(len(possible)+1):
                for choice in combinations(sorted(possible), size):
                    edges = frozenset(choice)
                    completed = edges | fill
                    original = width(n, edges)
                    optimum = width(n, completed)
                    stats['guide and graph pairs'] += 1
                    assert original <= optimum
                    for cap in range(1, max(n, 1)+1):
                        tree = fix(guide, edges, cap)
                        assert (tree is not None) == (optimum < cap), (guide, edges, cap)
                        stats['trials'] += 1
                        if tree is None:
                            stats['rejected'] += 1
                            stats['rejected only after fill'] += int(original < cap)
                        else:
                            check(tree, vertices, completed, cap, guide)
                            stats['verified trees'] += 1
                            stats['clique fork successes'] += int(completed == edges)
    assert stats['verified trees'] and stats['clique fork successes']
    if len(parents) > 1:
        assert stats['rejected only after fill']
    print('parents', parents, 'through', limit, dict(sorted(stats.items())))


def main():
    replay((-1,), 4)
    replay((-1, 0, 0), 4)
    replay((-1, 0, 0, 1, 1), 3)
    replay((-1, 0, 0, 2, 2), 3)

    # Endpoints of a path of length two fit the root at width one, yet
    # requiring them together at the tip forces the triangle completion.
    path = frozenset({0b011, 0b110})
    obstruction = (0b101, (0b111,), (0b101,))
    triangle = path | {0b101}
    assert width(3, path) == 1 and width(3, triangle) == 2
    assert fix(obstruction, path, 2) is None
    check(fix(obstruction, path, 3), 0b111, triangle, 3, obstruction)

    # Both forks of this nested guide are edges of a six-vertex path.
    path = frozenset(3 << i for i in range(5))
    nested = (0b001100, (0b000110, (0b000011,), (0b000110,)), (0b111000,))
    assert width(6, path) == 1 and fix(nested, path, 1) is None
    check(fix(nested, path, 2), 0b111111, path, 2, nested)
    print('path obstruction and nested clique forks passed', roots.cache_info())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
