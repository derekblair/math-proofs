"""Replay the 127-edge exclusion with four blanks, 23 singletons and 39 marks."""
from itertools import combinations, combinations_with_replacement, product
from math import comb


def inventories():
    # FivePacking.at_most_two and total degree deficit 18.
    for f, g in product(range(3), range(10)):
        h = 18-3*f-2*g
        if h >= 0:
            yield f, g, h


def neighborhoods():
    # The sides are disjoint. Record sixes and sevens on each, leaving
    # out the other center if the two vertices of degree five are joined.
    for edge in (0, 1):
        sides = [(i, j) for i, j in product(range(6), repeat=2)
                 if i+j+edge <= 5 and 2*i+j+3*edge >= 6]
        tested = 0
        for f, g, h in inventories():
            if f != 2 or f+g+h > 10:
                continue
            for (i, j), (k, l) in product(sides, repeat=2):
                if i+k > g or j+l > h:
                    continue
                tested += 1
                outside = g+h-i-j-k-l
                # A five has row sum at most 34 and at most 20 private
                # vertices. At least four low vertices are distant.
                far = (61-34-20+1)//2
                if edge:
                    if outside < far:
                        continue
                    assert outside == far
                    # All outsiders miss the first side. A six there
                    # cannot hit the other side beyond its own center
                    # (two common neighbors with the opposite five).
                    # Its neighbor deficit would be only three.
                    assert i > 0 and 6+3 < 10
                else:
                    assert outside == 0
                    # At least three distant from one center lie in
                    # the opposite side and see just its center among
                    # low vertices. Each needs degree at least seven.
                    assert min(j, l) < far-1
        assert tested
        print('joined' if edge else 'separated', 'side allocations', tested, 'survive', 0)


def gain(i, d):
    copies = comb(6-i, 2)
    return max(0, (9-i)*copies+d*(i*(9-i)//2-7)+14*i-70-9*(i == 0))


def gain_floor():
    for d in range(5, 9):
        for i in range(10-d):
            u = int(i >= 2)
            assert 3*(d < 8) <= gain(i, d)+3*u
            assert 24+2*(i+2*(i == 0)+(i == 1)) <= gain(i, d)+3*d+6*u+5*(d == 5)+4
    # Independently minimize the actual gain. A blank costs at least as
    # much as a singleton, with equality at degree eight. Four eights
    # remain for the blanks even after assigning all seven large labels.
    shapes = [(d, t, q) for d, t, q in product(range(8), repeat=3)
              if d+t+q == 34-4-23 and 2*d+3*t+4*q == 39-23]
    assert shapes == [(5, 2, 0), (6, 0, 1)]
    assert all(gain(0, d) >= gain(1, d) for d in range(5, 9))
    assert gain(0, 8) == gain(1, 8) == 0
    costs = []
    for f, g, h in inventories():
        if f == 2 and f+g+h <= 10:
            continue
        by_low = 3*(f+g+h)-3*7
        by_fives = 24*34+2*(39+2*4+23)-3*254-6*7-5*f-4*34
        assert max(by_low, by_fives) >= 11
        degrees = [5]*f+[6]*g+[7]*h+[8]*(34-f-g-h)
        assert sum(degrees) == 254 and degrees.count(8) >= 11
        for d, t, q in shapes:
            for doubles, triples in product(combinations_with_replacement((5, 6, 7), d),
                                            combinations_with_replacement((5, 6), t)):
                support = doubles+triples+(5,)*q
                if any(support.count(v) > degrees.count(v) for v in (5, 6, 7)):
                    continue
                large = sum(gain(i, v) for i, v in zip([2]*d+[3]*t+[4]*q, support))
                exterior = sum((degrees.count(v)-support.count(v))*gain(1, v) for v in (5, 6, 7))
                assert large+exterior >= max(by_low, by_fives)
                costs.append(large+exterior)
    assert len(costs) == 153 and min(costs) == 11
    print('degree allocations', len(costs), 'minimum gain', min(costs))
    return min(costs)


def triple_weight():
    # Each complementary set of three rows contains at least 23-12
    # singletons. For joined triples the two sets partition the marks.
    side = (18-(23-12))//2
    joined = (2*18-23-6)//2
    assert side == joined == 3
    pairs = list(combinations(range(5), 2))
    graphs = 0
    maxima = [0, 0]
    for mask in range(1 << len(pairs)):
        adj = [0]*5
        for p, (u, v) in enumerate(pairs):
            if mask >> p & 1:
                if adj[u] & adj[v]:
                    break
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        else:
            graphs += 1
            sides = [s for s in range(32) if s.bit_count() <= side and
                     all(not (s >> u & 1 and s & row) for u, row in enumerate(adj))]
            for a, b in product(sides, repeat=2):
                if (a & b).bit_count() > 2:
                    continue
                n = a.bit_count()+b.bit_count()
                w = 4*n+2*mask.bit_count()
                maxima[0] = max(maxima[0], w)
                if not a & b and n <= joined:
                    maxima[1] = max(maxima[1], w+8)
    assert graphs == 388 and maxima == [32, 32]
    print('triangle-free graphs', graphs, 'max weights separated and joined', maxima)
    return max(maxima)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    neighborhoods()
    lower = 10*4+(72-12*4)+2*gain_floor()-52
    c = (4*4+10-23)//2
    quad = ((39-34+4-3)**2+12*c)//2
    assert quad == 24
    upper = max(quad, triple_weight())
    assert lower >= 34 > upper
    print('quad cap', quad, 'weight required', lower, 'available', upper)
