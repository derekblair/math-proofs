"""Independent five-blank test at 131 edges, 39 incidences (paper §§180–183).

Enumerate the larger labels and bound H using only disjointness and
triangle freedom. A survivor is a candidate inventory, not a graph.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb

MARKS = range(6)
BITS = [tuple(a for a in MARKS if (m >> a) & 1) for m in range(64)]
BY_SIZE = {i: [m for m in range(64) if len(BITS[m]) == i] for i in (2, 3, 4)}
REVERSE = [int(f"{m:06b}"[::-1], 2) for m in range(64)]
# Index (K,a) by 6*K+a. Adding label m uses a slot whenever a is in m
# and m is contained in K.
SLOTS = [[6*k+a for k in range(64) if k & m == m for a in BITS[m]]
         for m in range(64)]


def profiles(groups, sizes):
    """Sort mark columns of equal group size and label rows of equal size
    lexicographically, ones first. A lexicographically greatest row-major
    matrix under both sets of permutations satisfies both conditions.
    Multiple representatives do no harm.
    """
    rows = list(groups)
    room = [3+len(bits)-groups[a] for bits in BITS for a in MARKS]
    placed = []

    def visit(rank, ties):
        if rank == len(sizes):
            yield tuple(placed)
            return
        size = sizes[rank]
        for m in BY_SIZE[size]:
            if rank and sizes[rank-1] == size and REVERSE[m] > REVERSE[placed[-1]]:
                continue
            if any((m >> a) & 3 == 2 for a in ties):
                continue
            if any(room[j] == 0 for j in SLOTS[m]):
                continue
            for a in BITS[m]:
                rows[a] += 1
            if all(6 - (len(sizes)-rank-1) <= n <= 8 for n in rows):
                placed.append(m)
                for j in SLOTS[m]:
                    room[j] -= 1
                yield from visit(rank+1, [a for a in ties if (m >> a) & 3 in (0, 3)])
                for j in SLOTS[m]:
                    room[j] += 1
                placed.pop()
            for a in BITS[m]:
                rows[a] -= 1

    yield from visit(0, [a for a in range(5) if groups[a] == groups[a+1]])


def lower(groups, labels):
    # k copies of a double leave cap 5-k on the two private groups
    # and the blanks missed by all k. Each other blank costs a contact.
    contacts = 0
    for m, k in Counter(labels).items():
        if len(BITS[m]) == 2:
            assert 1 <= k <= 5
            cap_order = (1, 3, 6, 9, 14)[5-k] - 1
            contacts += max(0, 5 + sum(groups[a] for a in BITS[m]) - cap_order)
    # The directed allowance at the blanks is at most 40-(30+f).
    # In the opposite direction the contacts cost at least one more each.
    blank = (10-groups.count(4)-contacts)//2
    return 2526 + 6*5 + 2*sum(groups) - 14*131 - 19*39 - blank


def possible(edges, target):
    """Branch on one triangle. All edge weights are positive."""
    if sum(edges.values()) < target:
        return False
    vertices = sorted({i for pair in edges for i in pair})
    for i, j, k in combinations(vertices, 3):
        triangle = ((i, j), (i, k), (j, k))
        if all(pair in edges for pair in triangle):
            return any(possible({e: w for e, w in edges.items() if e != pair}, target)
                       for pair in triangle)
    return True


def scan(p):
    r = 29-p
    count = raw = left = 0
    for groups in combinations_with_replacement(range(5), 6):
        if sum(groups) != p:
            continue
        for sizes in combinations_with_replacement((4, 3, 2), r):
            if sum(sizes) != 39-p:
                continue
            assert sum(n-1 for n in sizes) == 10
            for labels in profiles(groups, sizes):
                count += 1
                need = lower(groups, labels)
                edges = {(i, j): (sizes[i]-1)*(sizes[j]-1)
                         for i, j in combinations(range(r), 2) if not labels[i] & labels[j]}
                if sum(edges.values()) >= need:
                    raw += 1
                    left += possible(edges, need)
    return count, raw, left


def main():
    # Recompute the slope-nine constant and the no-slack vertex inequality.
    assert 34*129-15*(160-4*9) == 2526
    for i in range(5):
        d = 9-i-(i == 0)
        assert (9-i)*comb(6-i, 2)+d*(i*(9-i)//2) >= 129-19*i+6*(i == 0)+2*(i == 1)
    assert [b for b in range(11) if 2*b*(10-b) >= 50] == [5]
    assert 2*(2526+30+46-14*131-19*39)-4 == 50
    print("private, profiles, disjointness, triangle-free")
    expected = {24: (671, 0, 0), 23: (5245, 0, 0), 22: (16498, 0, 0),
                21: (20292, 45, 0), 20: (11767, 2482, 300), 19: (6613, 6431, 4714)}
    for p in range(24, 18, -1):
        counts = scan(p)
        print(p, *counts, flush=True)
        assert counts == expected[p]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("checks require assertions")
    main()
