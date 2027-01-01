"""Check the opposite deletions and the lower bound x + 2y >= 24.

This replay uses all seven-subsets of the fifteen vertices directly.
It shares neither the contact test nor the search tables of short_pockets.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def edge_contributions():
    """Check the identity of §267 on every possible individual edge.

    Give the deleted center index zero in each graph separately.
    Each set of five centers is independent. The two independent sevens
    and the remaining fifteen are common positions in both graphs.
    """
    centers = set(range(5))
    outside = set(range(5, 34))
    u, v = set(range(5, 12)), set(range(12, 19))
    rest = outside-u-v
    shared = incident = 0
    for x, y in combinations(outside, 2):
        if {x, y} <= u or {x, y} <= v:
            continue
        in_cuts = sum(x not in side and y not in side for side in (u, v))
        assert in_cuts == int(x in rest) + int(y in rest)
        shared += 1
    for deleted, opposite in ((u, v), (v, u)):
        for b, x in product(centers, outside):
            if b == 0 and x not in deleted:
                continue
            in_cut = b != 0 and x not in deleted
            assert int(in_cut) == int(x in rest) + int(x in opposite)
            incident += 1
    assert (shared, incident) == (364, 246)
    print('edge contributions on outsiders', shared, 'to centers', incident)


def opposite_cuts():
    """The two link counts are seven plus at most six extra contacts."""
    def small(mass, links):
        return mass <= 158 or (mass == 160 and links == 13)

    total = special = 0
    for a, b in product(range(7, 14), repeat=2):
        budget = 2*(135+a+b)
        for m in range(0, budget+1, 2):
            for n in range(0, budget-m+1, 2):
                assert small(m, a) or small(n, b)
                total += 1
                special += min(m, n) >= 160
    assert (total, special) == (600250, 5)
    print('ordered mass and link choices', total, 'requiring the 80-edge case', special)


def matchings():
    """Fix the first two matchings. Simultaneous renaming conjugates the third."""
    orders = list(permutations(range(4)))
    deranged = {p for p in orders if all(i != p[i] for i in range(4))}
    for p in ((1, 2, 3, 0), (1, 0, 3, 2)):
        orbit = {tuple(q[p[q.index(i)]] for i in range(4)) for q in orders}
        assert orbit <= deranged
        deranged -= orbit
        yield [(i, i+4) for i in range(4)] + [(i, i+8) for i in range(4)] + [
            (4+i, 8+p[i]) for i in range(4)]
    assert not deranged


def chord():
    """At y=5 check the independent sets used for the nonbipartite chord."""
    # Two disjoint six-cycles remain bipartite under one cross edge.
    # An internal chord of either cycle joining like parities makes a triangle.
    # In a twelve-cycle the only remaining same-parity chord has distance four.
    for n, distances in [(6, []), (12, [4])]:
        assert [d for d in range(4, n//2+1, 2) if d % 3] == distances
    edges = [(i, (i+1) % 12) for i in range(12)] + [(0, 4)]
    free = [set(range(1, 12, 2)), set(range(2, 12, 2)), {0, 2, 6, 8, 10},
            {0, 2, 5, 8, 10}, {2, 4, 6, 8, 11}]
    assert all(not {a, b} <= side for side in free for a, b in edges)
    choices = list(map(set, combinations(range(12), 5)))
    for side in free:
        choices = [s for s in choices if len({v % 3 for v in s & side}) >= len(side)-3]
    assert not choices


def four_contacts(rows, side):
    """Charge three disjoint sets of edges when the contacts split 2,1,1."""
    groups = [{v for v in side if v//4 == i} for i in range(3)]
    u, v, w = sorted(groups, key=len, reverse=True)
    assert (len(u), len(v), len(w)) == (2, 1, 1)
    t = set(range(12)).difference(side)
    assert sum(len(rows[a] & t) for a in t) >= 20
    # Any independent triple in the remainder extends by U and the two
    # pair vertices opposite the singleton groups. Thus at most five remain.
    assert len(t.difference(*(rows[a] for a in u))) <= 5
    # Each of these three matching edges touches a singleton contact.
    for a, b in [(v, u), (w, u), (v, w)]:
        assert any(y//4 == min(b)//4 for y in rows[min(a)])


def replay():
    # Bit j names the j-th seven-subset. A present edge blocks all sets
    # containing both ends. The last three vertices are the opposite pairs.
    blocked = {e: 0 for e in combinations(range(15), 2)}
    for j, side in enumerate(combinations(range(15), 7)):
        for e in combinations(side, 2):
            blocked[e] |= 1 << j
    seven_sets = comb(15, 7)
    all_sets = (1 << seven_sets)-1
    contacts = {}
    # A missing group would give seven with the three pair vertices.
    # x >= 12 by matching, so only y <= 6 can have nonpositive gap.
    for y in range(3, 7):
        contacts[y] = []
        for side in combinations(range(12), y):
            if len({v//4 for v in side}) != 3:
                continue
            allowed = all_sets
            for v in side:
                allowed &= ~blocked[v, 12+v//4]
            contacts[y].append((side, allowed))

    graphs, equality = Counter(), Counter()
    for base in matchings():
        rows = [set() for _ in range(12)]
        pool = all_sets
        for a, b in base:
            rows[a].add(b)
            rows[b].add(a)
            pool &= ~blocked[a, b]
        extra = [(a, b) for a, b in combinations(range(12), 2)
                 if a//4 != b//4 and b not in rows[a]]

        def visit(start, x, free):
            graphs[x] += 1
            for y in range(3, (24-x)//2+1):
                for side, mask in contacts[y]:
                    if free & mask:
                        continue
                    if y == 4:
                        four_contacts(rows, side)
                    assert x+2*y == 24
                    equality[x, y] += 1
            # y=3 is impossible even without a bound on x. The nine
            # untouched vertices contain an independent four by R(3,4).
            if x == 16:
                return
            for i in range(start, len(extra)):
                a, b = extra[i]
                if rows[a].isdisjoint(rows[b]):
                    rows[a].add(b)
                    rows[b].add(a)
                    visit(i+1, x+1, free & ~blocked[a, b])
                    rows[a].remove(b)
                    rows[b].remove(a)

        visit(0, 12, pool)

    assert graphs == {12: 2, 13: 48, 14: 504, 15: 3036, 16: 11568}
    assert equality == {(12, 6): 4, (14, 5): 48, (16, 4): 48}
    print('normalized pocket graphs', sum(graphs.values()), 'seven-sets', seven_sets)
    print('gap zero by (x,y)', sorted(equality.items()), 'total', sum(equality.values()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    edge_contributions()
    opposite_cuts()
    chord()
    replay()
