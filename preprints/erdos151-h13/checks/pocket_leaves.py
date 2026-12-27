"""Check the pocket gap without a matching enumeration or cycle normal form."""
from itertools import combinations, product


def removal():
    # r vertices touched by the two cheaper pair vertices, u other
    # marked vertices, t unmarked. The cost of removing r vertices
    # of degree at least two subtracts their internal edges once.
    cases = []
    for r, u, t, y in product(range(3), range(5), (7, 8), (4, 5)):
        if t+u+r != 12 or r+u > y:
            continue
        missed = (0, 2, 5, 8, 13)[4-u]
        cost = {7: 6, 8: 10}[t]+max(0, t-missed)+2*r-r*(r-1)//2
        assert cost+2*y >= 24
        cases.append((r, u, t, y, cost))
    print('concentrated cases', len(cases), 'least edges by contacts',
          [(y, min(x[-1] for x in cases if x[3] == y)) for y in (4, 5)])


def leaves():
    vertices = set(range(7))
    pairs = list(combinations(range(7), 2))
    triples = list(combinations(range(7), 3))
    fours = list(combinations(range(7), 4))
    tested = kept = choices = 0
    for size in range(7):
        for edges in combinations(pairs, size):
            tested += 1
            adj = [set() for _ in vertices]
            for x, y in edges:
                adj[x].add(y)
                adj[y].add(x)
            if any(adj[x] & adj[y] for x, y in edges):
                continue
            if any(all(not adj[x].intersection(s) for x in s) for s in fours):
                continue
            kept += 1
            leaf = {x for x in vertices if len(adj[x]) == 1}
            assert size == 6 and len(leaf) == 2 and tuple(sorted(leaf)) in edges
            # A marked pair has at most two contacts. Test every set of
            # at most two endpoints by the cap on the other vertices.
            missed = [s for s in triples if all(not adj[x].intersection(s) for x in s)]
            hits = []
            for n in range(3):
                for endpoints in combinations(range(7), n):
                    choices += 1
                    if all(set(endpoints).intersection(s) for s in missed):
                        hits.append(set(endpoints))
            assert hits == [leaf]
    assert tested == 82160 and kept == 252 and choices == 7308
    print('graphs through six edges', tested, 'retained', kept, 'endpoint sets', choices)


def split():
    # Test all pocket assignments for the two adjacent leaves, each
    # of which meets vertices in two distinct marked pockets.
    cases = 0
    for a, b, x, y in product(range(3), repeat=4):
        if a != b and x not in (a, b) and y not in (a, b):
            cases += 1
            assert x == y
    assert cases == 6
    print('common pocket forced in', cases, 'ordered assignments')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    removal()
    leaves()
    split()
