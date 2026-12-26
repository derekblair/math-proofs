"""Independent local tests of §§172–177. No graph or coloring oracle is used."""
from itertools import combinations, product


def transfers():
    cases = 0
    for goal, order, first, second, smaller in (
            (9, 30, 29, 18, 24), (10, 38, 36, 23, 30), (11, 46, 43, 29, 38)):
        # At the original order test all legal host/live degree pairs
        # of the three high vertices. The first vertex is the anchor.
        types = [(d, l) for d in range(8, goal) for l in range(8, d+1)]
        for (d, _), (a, b), (c, e) in product(types, repeat=3):
            assert order > first + (a-b)
            left = order - 1 - d + 3
            assert left >= smaller
            assert left > second + 1 + (a-b) + (c-e)
            cases += 1
    for order, second in ((39, 29), (46, 36)):
        assert order > second + 1 + 4 + 4
    print(cases, 'degree triples and both final transfers passed')


def links():
    # Fix an edge uv of a triangle-free link. No third vertex can
    # see both. For each eligible endpoint test all triangle-free
    # completions on three of its nonneighbors.
    profiles = checks = 0
    for n in (8, 9, 10):
        for contacts in product((0, 1, 2), repeat=n-2):
            profiles += 1
            ends = [side for side in (1, 2) if n-2-contacts.count(side) >= 3]
            assert ends
            for side in ends:
                choice = [i for i, c in enumerate(contacts) if c != side][:3]
                for mask in range(7):
                    missing = [(v, w) for bit, (v, w) in enumerate(combinations(choice, 2))
                               if not mask >> bit & 1]
                    assert any(contacts[v] != side and contacts[w] != side for v, w in missing)
                    checks += 1
    print(profiles, 'link profiles,', checks, 'three-vertex tests')


def locks():
    # Retain only exclusive and common core candidates. Any failure
    # of uniqueness or the common bound has one of the last three
    # induced patterns below. Additional unrepresented vertices can
    # only supply further choices of W. All shown leaf contacts are live.
    for pattern in ('XY', 'XYC', 'XXY', 'XYY', 'XYCC'):
        points = range(4, 4+len(pattern))
        a, b, c, z = range(4)
        links = [{i for i in points if pattern[i-4] in side} for side in ('XC', 'YC')]
        fixed = {(a, b), (b, c), (b, z)}
        fixed.update((v, i) for v, side in zip((a, c), links) for i in side)
        free = list(combinations([z, *points], 2))
        legal = locked = 0
        for mask in range(1 << len(free)):
            edges = fixed | {e for bit, e in enumerate(free) if mask >> bit & 1}
            if any(all(e in edges for e in combinations(q, 2))
                   for q in combinations(range(4+len(pattern)), 4)):
                continue
            legal += 1
            safe = [(v, w) for v, w in combinations(points, 2) if
                    (v, w) not in edges or all(not {v, w} <= s for s in links)]
            assert safe
            if all(all(e in edges for e in combinations((z, v, w), 2)) for v, w in safe):
                locked += 1
        assert bool(locked) == (pattern in ('XY', 'XYC'))
        print(pattern, 'K4-free', legal, 'locked', locked)
    for center, a, c, common in product(range(9, 14), range(5), range(5), range(2)):
        blocked = center + a + c + common + 2
        assert 61 - blocked + 3 >= 40
    assert all(39 - n + 3 >= 39 for n in (1, 2, 3))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    transfers()
    links()
    locks()
