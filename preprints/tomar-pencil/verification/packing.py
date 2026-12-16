"""Check the local example on pages 18 and 19. Run with assertions enabled."""

from collections import Counter
from itertools import combinations, permutations, product

F = range(3)
PLANE = frozenset(product(F, repeat=2))
DIRECTIONS = (*F, 3)  # 3 denotes the vertical direction.
AXIS = frozenset((4, d, 0) for d in DIRECTIONS)


def row(u, a, i, b):
    """The last symbol belongs to the distinguished column, outside the arc."""
    sides = [((i + c * u) % 3, (b + c * a) % 3) for c in F]
    return ((u, a), *sides, ((i + a) % 3, (b - u) % 3))


def transversal(symbols):
    return frozenset((j, x, y) for j, (x, y) in enumerate(symbols[:4]))


def line(column, direction, intercept):
    points = {(column, x, y) for x, y in PLANE
              if (x if direction == 3 else (y - direction * x) % 3) == intercept}
    return frozenset(points | {(4, direction, 0)})


def pairs(items):
    return {frozenset((a, b)) for a, b in combinations(items, 2)}


def candidates(*, require_distinct_extra=True):
    """Enumerate all completions in the example, using the coordinates on page 19."""
    affine = {}
    for j, d, h in product((1, 2, 3), DIRECTIONS, F):
        block = line(j, d, h)
        affine[j, frozenset((x, y) for col, x, y in block if col == j)] = block
    for direction, intercept in product(DIRECTIONS, F):
        common = line(0, direction, intercept)

        def point(x, y, offset):
            if direction == 3:
                return (x + offset) % 3, y
            return y, (x + direction * y + offset) % 3

        table = {(u, a, i, b): row(*point(u, a, intercept), *point(i, b, 0))
                 for u, a, i, b in product(F, repeat=4)}
        positions = tuple(product((1, 2), F))
        for p, q in product(permutations(F), repeat=2):
            for values in product(F, repeat=6):
                six = [table[u, a, i, b] for (u, a), i, b in zip(positions, p + q, values)]
                if require_distinct_extra and len({r[4] for r in six}) != 6:
                    continue
                sides = []
                for j in (1, 2, 3):
                    unused = PLANE.difference(r[j] for r in six)
                    block = affine.get((j, unused))
                    if block is None:
                        break
                    sides.append(block)
                if len(sides) != 3 or len(common.union(*sides)) != 16:
                    continue
                yield frozenset({common, *sides, *map(transversal, six)})


def divisibility(targets):
    """All ordered pairs in the witness are required, in groups of thirty."""
    witness = {transversal(row(u, a, a, -u % 3)) for u, a in PLANE}
    assert len(witness) == 9 and pairs(witness) <= targets
    choices = list(candidates())
    assert len(set(choices)) == len(choices)
    assert all(len(c) == 10 and pairs(c) <= targets for c in choices)
    counts = Counter(len(c & witness) for c in choices)
    assert counts == {0: 384, 1: 576, 6: 12}
    assert (2 * len(pairs(witness))) % 30 == 12
    print(f"{len(choices)} candidates, intersection counts {sorted(counts.items())}")


def check():
    rows = [row(*t) for t in product(F, repeat=4)]
    for j, k in combinations(range(5), 2):
        assert len({(r[j], r[k]) for r in rows}) == 81

    arc = AXIS.union(product(range(4), F, F))
    blocks = {line(*t) for t in product(range(4), DIRECTIONS, F)}
    blocks.update(map(transversal, rows))
    blocks.add(AXIS)
    assert len(arc) == 40 and len(blocks) == 130
    assert all(len(block) == 4 for block in blocks)
    assert set().union(*(pairs(block) for block in blocks)) == pairs(arc)
    assert 130 * 6 == len(pairs(arc))

    # Two triples in columns U and V_0 force all nine rows of a subarray.
    triples = list(map(frozenset, combinations(PLANE, 3)))
    direction = {frozenset((x, y) for j, x, y in line(0, d, h) if j == 0): d
                 for d, h in product(DIRECTIONS, F)}
    subarrays = set()
    for a, b in product(triples, repeat=2):
        square = [r for r in rows if r[0] in a and r[1] in b]
        assert len(square) == 9
        parts = tuple(frozenset(col) for col in zip(*square))
        if list(map(len, parts)) != [3, 3, 3, 3, 9]:
            continue
        assert len({direction[t] for t in parts[:4]}) == 1
        subarrays.add(parts[:4])
    vertical = [frozenset((j, x) for x in F) for j in F]
    assert all((vertical[0], t, t, t) in subarrays for t in vertical)

    targets = {frozenset((l, m)) for l, m in combinations(blocks, 2) if l.isdisjoint(m)}
    for e in PLANE:
        fixed = {transversal(r) for r in rows if r[4] == e} | {AXIS}
        assert len(fixed) == 10 and pairs(fixed) <= targets
        targets -= pairs(fixed)
    assert len(targets) == 108 * 45
    for i, j in product(F, repeat=2):
        square = [r for r in rows if r[1][0] == i and r[2][0] == j]
        assert len(square) == 9 and all(r[3][0] == (-i - j) % 3 for r in square)
        if i != j:
            assert pairs(map(transversal, square)).isdisjoint(targets)

    marked = line(0, 3, 0)
    used = set()
    for s, h in product(F, repeat=2):
        chosen = set()
        for u, a in product((1, 2), F):
            i = (a + 1 - s * u) % 3
            chosen.add(transversal(row(u, a, i, (s * i + h - u) % 3)))
        complete = chosen | {marked} | {line(c + 1, (s + c) % 3, (h - c) % 3) for c in F}
        assert len(chosen) == 6 and len(complete) == 10 and complete <= blocks
        assert set().union(*complete) == arc
        assert pairs(complete) <= targets and used.isdisjoint(pairs(complete))
        used.update(pairs(complete))
    assert len(used) == 9 * 45
    assert all(p in used for p in targets if marked in p)
    assert len(subarrays) == 36
    print(f"{len(subarrays)} subarrays, 9 spreads, {len(used)} distinct unordered pairs, "
          f"{sum(marked in p for p in used)} pairs through the marked block")
    divisibility(targets)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    check()
