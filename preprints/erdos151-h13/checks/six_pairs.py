"""Two triples and six doubles at five blanks and 39 incidences.

Use w >= 36+4q and bill+2+4q <= w, where q = i+j and bill = P+R.
Only layers with these extra bounds enter this check.
"""
from collections import Counter, defaultdict
from itertools import combinations, product


V = range(6)
PAIRS = list(combinations(V, 2))
TRIPLES = list(combinations(V, 3))
FULL = (1 << 6)-1
bits = int.bit_count


def vertices(mask):
    return [v for v in V if mask >> v & 1]


def graphs():
    by_mass = defaultdict(list)
    for mask in range(1 << len(PAIRS)):
        adj = [0]*6
        for p, (u, v) in enumerate(PAIRS):
            if mask >> p & 1:
                if adj[u] & adj[v]:
                    break
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        else:
            mass = sum(map(bits, adj))
            assert mass <= 18 and mass % 2 == 0
            by_mass[mass].append(adj)
    assert sum(map(len, by_mass.values())) == 5789
    assert len(by_mass[16]) == 105 and len(by_mass[18]) == 10
    return by_mass


def labels_and_costs():
    pairs = [set(pair) for pair in PAIRS]
    label_choices = 0
    for a, b in combinations(pairs, 2):
        for c, d in combinations(pairs, 2):
            if (a | b) & (c | d):
                continue
            assert len(a | b) == len(c | d) == 3
            assert a | b | c | d == set(V)
            label_choices += 1
    # Distinct pairs on three marks exhaust the side. Any common
    # neighbor must use only marks on the opposite side.
    for triple in TRIPLES:
        for a, b in combinations((p for p in pairs if p <= set(triple)), 2):
            assert a & b and a | b == set(triple)
    groups = pair_tests = side_tests = 0
    for v in product(range(5), repeat=6):
        if sum(v) != 21:
            continue
        groups += 1
        floor = sum(6 if t == 4 else 5 for t in v)
        assert floor >= 33
        for a, b in PAIRS:
            pair_tests += 1
            g = v[a]+v[b]
            # Three doubles on this pair violate the two-mark slots.
            # A repeated pair requires at least 5+g-8 blank contacts.
            assert 6+g > 10 and floor+5+g-8 > 34
        for side in TRIPLES:
            g = sum(v[a] for a in side)
            full = sum(v[a] == 4 for a in side)
            assert 9 <= g <= 12
            if g >= 11:
                # Repetition on two of the marks would use four slots.
                assert all(v[a]+v[b]+4 > 10 for a, b in combinations(side, 2))
            for k in range(7):
                if 2*k+g > 15:
                    continue
                side_tests += 1
                # Removing a triple leaves at most seventeen private
                # vertices, doubles and missed blanks on its side.
                contacts = max(0, 5+g+k-17)
                if g+k > 12:
                    assert floor+(full+2)*contacts > 36
    assert (groups, label_choices, pair_tests, side_tests) == (56, 180, 840, 3360)
    print('private profiles', groups, 'pair costs', pair_tests, 'side costs', side_tests)
    print('complete crossing label choices', label_choices)


def square_and_cubic(by_mass):
    common = Counter()
    sparse = 0
    for m in (16, 18):
        for adj in by_mass[m]:
            for x, y in PAIRS:
                if adj[x] >> y & 1:
                    continue
                a, b = adj[x], adj[y]
                common[bits(a & b)] += 1
                if bits(a & b) < 2:
                    assert not a & b and bits(a) == bits(b) == 2
                    assert all(adj[u] & b == b for u in vertices(a))
            if m == 18:
                assert all(bits(row) == 3 for row in adj)
                for triple in TRIPLES:
                    s = sum(1 << u for u in triple)
                    if sum(bits(adj[u] & s) for u in triple) <= 2:
                        sparse += 1
                        assert all(adj[u] == FULL ^ s for u in triple)
    assert common == {0: 90, 2: 450, 3: 240, 4: 15} and sparse == 20
    print('nonedges by common neighbors', sorted(common.items()), 'cubic sparse triples', sparse)


def apart(by_mass):
    cross = 0
    for a in range(7):
        for degrees in product(range(a+1), repeat=6-a):
            if sum(degrees) >= 6:
                assert sum(d >= 2 for d in degrees) >= 2
                cross += 1
    for r in range(4):
        for degrees in product(range(3), repeat=r):
            for inside in range(r*r//2+1):
                if inside+2*sum(degrees) >= 16:
                    assert min(degrees) == 2 and inside > 0
    # Check the deletion argument even on the scalar relaxations
    # that may not be realized by a graph.
    cases = Counter()
    for a, b, q, m in product(range(7), range(7), range(3), range(19)):
        if 4*(a+b)+m < 36+4*q:
            continue
        for c in range(min(a, b, q)+1):
            z = 6+c-a-b
            if z < 0:
                continue
            if z == 0:
                assert m >= 12
                cases['covered'] += 1
            elif c:
                assert m > 12+2*z
                cases['deletion'] += 1
            else:
                assert q == 0 and z == 1 and m >= 16 and max(a, b) >= 3
                cases['missed'] += 1
    # Fix neighborhoods up to permutation. Their overlap is at most
    # i+j, so below mass 12 even the lower weight bound is impossible.
    layouts = 0
    for a, b, i, j in product(range(7), range(7), range(2), range(2)):
        q = i+j
        for c in range(min(a, b, q)+1):
            if a+b-c > 6:
                continue
            left = (1 << a)-1
            right = ((1 << b)-1) << (a-c)
            for m, family in by_mass.items():
                w = 4*(a+b)+m
                if w < 36+4*q:
                    continue
                assert m >= 12
                for adj in family:
                    if any(adj[u] & left for u in vertices(left)):
                        continue
                    if any(adj[u] & right for u in vertices(right)):
                        continue
                    if any(bits(row & left) > 2+i or bits(row & right) > 2+j for row in adj):
                        continue
                    layouts += 1
                    assert w < 38+4*q and w-2-4*q <= 34
                    # At this bill the labels are distinct. Two rows
                    # seeing two first-side pairs force the other triple
                    # onto the opposite side. Together the slots fail.
                    assert left | right == FULL
                    assert sum(bits(adj[u] & left) >= 2 for u in vertices(FULL ^ left)) >= 2
                    assert 2*6+21 > 2*15
    assert cases == dict(covered=165, deletion=27, missed=18)
    assert cross == 41 and layouts == 8
    print('apart scalar cases', sorted(cases.items()), 'cross degrees', cross, 'layouts', layouts)


def adjacent_profiles():
    profiles = Counter()
    shapes = set()
    for i, j, g, k, l in product(range(2), range(2), range(9, 13), range(7), range(7)):
        if 2*k+g > 15 or 2*l+21-g > 15:
            continue
        assert k+l <= 4
        for a, b, m in product(range(l+1), range(k+1), range(0, 19, 2)):
            w = 4*(a+b+2)+m
            if w < 36+4*(i+j):
                continue
            for bill in range(33, w-2-4*(i+j)+1):
                if bill <= 36:
                    if g+k > 12 or 21-g+l > 12:
                        continue
                    assert k+l <= 3
                assert i == j == 0 and m >= 16 and k == b and l == a
                if a+b == 4:
                    assert g >= 11 or 21-g >= 11
                    profiles['four'] += 1
                else:
                    assert a+b == 3
                    if m == 18:
                        profiles['cubic'] += 1
                    else:
                        assert m == 16 and bill <= 34
                        profiles['square'] += 1
                shapes.add((a, b, m, g))
    assert profiles == dict(four=24, cubic=16, square=8) and len(shapes) == 16
    print('adjacent scalar cases', sorted(profiles.items()), 'shapes', len(shapes))
    return shapes


def adjacent(by_mass):
    checked = Counter()
    for a, b, m, g in sorted(adjacent_profiles()):
        left = (1 << a)-1
        right = ((1 << b)-1) << a
        s = left | right
        for adj in by_mass[m]:
            if any(adj[u] & left for u in vertices(left)):
                continue
            if any(adj[u] & right for u in vertices(right)):
                continue
            if any(bits(adj[u] & s) > 1 for u in vertices(s)):
                continue
            if any(max(bits(row & left), bits(row & right)) > 2 for row in adj):
                continue
            if a+b == 4:
                checked['four'] += 1
                # The side with at least eleven private vertices has
                # distinct labels. Two hits there would put another
                # double on the opposite side, beyond k+l = 4.
                rich = right if g >= 11 else left
                assert any(bits(adj[u] & rich) >= 2 for u in vertices(FULL ^ s))
            elif m == 18:
                checked['cubic'] += 1
                assert min(a, b) == 1
                assert all(adj[u] == FULL ^ s for u in vertices(s))
                # The labels on opposite sides are disjoint. All
                # three remaining doubles would have the same pair.
                assert 2*3+(21-4*4) > 10
            else:
                large, other = (left, b) if a >= 2 else (right, a)
                u, v = vertices(large)[:2]
                # Overlapping pairs require two common neighbors.
                # Both labels then fit the opposite triple, which has
                # room for only 'other' doubles.
                common = bits(adj[u] & adj[v])
                if common < 2:
                    checked['square'] += 1
                    assert common == 0 and bits(adj[u]) == bits(adj[v]) == 2
                    assert all(adj[w] & adj[v] == adj[v] for w in vertices(adj[u]))
                else:
                    checked['overlap'] += 1
                    assert common > other
    assert checked == dict(cubic=2, four=2, overlap=36, square=12)
    print('adjacent graph tests', sorted(checked.items()), 'survivors', 0)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    families = graphs()
    labels_and_costs()
    square_and_cubic(families)
    apart(families)
    adjacent(families)
