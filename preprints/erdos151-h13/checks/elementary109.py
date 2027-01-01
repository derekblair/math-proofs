"""Small checks for the linked sixes, without numbering any cut graph.

Assume the marked floors in linked109.labels and the nine-pair count.
All graphs are triangle-free.  Use the order limits 2, 5, 8, 13 and 17
for independence caps one through five.  No floor at cap six is needed.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import sys


def cross(n, u):
    # F has n vertices and cap two.  U is independent of size u and
    # F together with U has cap three.  A pair in U misses at most two
    # vertices in F.  A triple must see all of F, and at n=4 equality
    # would give two vertices seeing only the same member of U.  They
    # are independent and can join the other two members of U.
    assert n in (4, 5) and u in (2, 3)
    return n - 2 if u == 2 else n + int(n == 4)


def masks():
    # Check the cross bounds on every labelled F.  Order the neighbours
    # in U by their masks on F, allowing repeated and empty masks.
    counts = Counter()
    for n in (4, 5):
        pairs = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            if any(sum(m & e == e for e in edges) not in (1, 2)
                   for m in range(1 << n) if m.bit_count() == 3):
                continue
            assert len(edges) >= {4: 2, 5: 5}[n]
            counts[n] += 1
            free = [m for m in range(1 << n) if not any(m & e == e for e in edges)]
            for u in (2, 3):
                for rows in combinations_with_replacement(free, u):
                    if all(m.bit_count() + sum(not m & r for r in rows) <= 3 for m in free):
                        assert sum(map(int.bit_count, rows)) >= cross(n, u)
                        counts[n, u] += 1
    assert counts == {4: 18, 5: 12, (4, 2): 267, (4, 3): 60, (5, 2): 120}
    print('F order, graphs, pair and triple masks')
    for n in (4, 5):
        print(n, counts[n], counts[n, 2], counts[n, 3])


def seventeen():
    # A degree below four in 17 at cap five must be three.  The cut V
    # has order 13 and cap four.  Its degrees are all four, leaving at
    # most one neighbour per vertex among the three restored neighbours.
    assert [d for d in range(4) if 17-1-d <= 13] == [3]
    assert 13-1-8 == 4 and 5-4 == 1
    # Their disjoint rows U_i in V leave F of cap two.  Adjoining the
    # other two neighbours gives cap three on F with any one row.
    costs = []
    for sizes in combinations_with_replacement(range(4), 3):
        n = 13 - sum(sizes)
        if n > 5:
            continue
        need = sum(cross(n, u) for u in sizes)
        room = 4*n - 2*{4: 2, 5: 5}[n]
        assert need > room
        costs.append((n, need, room))
    assert costs == [(5, 13, 10), (4, 15, 12)]
    print('17 cap five, F size, minimum and maximum cross edges', sorted(costs))


def no_edge():
    # C consists of five independent doubles.  O contains sixteen
    # private vertices and the two blanks.  For every omitted double
    # the other four hit at least eleven vertices of O, since the
    # missed vertices together with the omitted double have cap three.
    cases = []
    for b in combinations_with_replacement(range(6), 5):
        total = sum(b)
        if total > 14 or total - max(b) < 18 + 1 - 8:
            continue
        cases.append(b)
        # A repeated contact with this nonempty subset of C costs at
        # least one hit whenever the omission leaves two members.
        for m in range(32):
            if m.bit_count() >= 2:
                assert any(total - x - ((m & ~(1 << i)).bit_count() - 1) < 11
                           for i, x in enumerate(b))
        # So the five rows are disjoint.  Every vertex in F sees at
        # most six vertices of O: a private sees its mark in H, and a
        # blank must meet both deleted private groups in Q.
        n = 18 - total
        assert n == 4
        required = 2*2 + sum(cross(n, x) for x in b)
        assert required == 26 > n * max(7-1, 8-2)
    assert cases == [(2, 3, 3, 3, 3)]
    print('independent doubles, row sizes, F degree demand and budget', cases[0], 26, 24)


def linked():
    # The five labels on four marks miss one pair.  The disjoint
    # pairs form a matching.  Its k edges cost at least k nonneighbors
    # of the shared double z by triangle freedom.
    labels = list(combinations(range(4), 2))[:-1]
    allowed = [(i, j) for i, j in combinations(range(5), 2)
               if set(labels[i]).isdisjoint(labels[j])]
    assert len(allowed) == 2 and len(set(sum(allowed, ()))) == 4
    assert all(sum(a != b and not set(a).isdisjoint(b) for b in labels) >= 3
               for a in labels)
    for k, g, p in product(range(3), range(2), range(27*7//2-84+1)):
        for t in range(6-k):
            # D is the sum of degrees in H on C.  Use 109+p in §732.
            upper = 10 + 92 - 10 + 35 + t + g - (109+p)
            assert upper <= 24-k
    # If k>0, D<=23.  A minimum degree d on C leaves 26-d vertices
    # at cap six, of minimum degree at least 8-d.  Every other double
    # sharing a mark loses that mark on deletion.  Thus d>=4.
    for d in (2, 3):
        assert 26-d-1-17 == 8-d
        assert 2*d + 3*(9-d) > 23
    # Two fours cannot share a mark: one survives with degree at most
    # three among 22 vertices at cap six.  Hence at most two fours.
    assert all(any(set(a) & set(b) for a, b in combinations(triple, 2))
               for triple in combinations(labels, 3))
    options = [(k, ds) for k in (1, 2) for ds in combinations_with_replacement(range(4, 8), 5)
               if ds.count(4) <= 2 and sum(ds) <= 24-k]
    assert options == [(1, (4, 4, 5, 5, 5))]
    # Each endpoint has at most one O contact: the other four are
    # independent, so at most eight of O can miss them.
    B = sum(options[0][1]) - 10 - 2
    assert B == 11 and 2+1+B-(18-8) == 4
    for edge in allowed:
        for i in edge:
            # Delete i.  The three surviving doubles drop to degree
            # four: each loses a mark, and 22 at cap six has min four.
            remaining = [set(a) - set(labels[i]) for j, a in enumerate(labels) if j not in edge]
            assert len(remaining) == 3 and all(len(a) == 1 for a in remaining)
            assert 5-1 == 22-1-17 == 4
            # Two share a surviving mark.  Deleting one leaves the
            # other with degree at most three, contrary to seventeen().
            assert any(a & b for a, b in combinations(remaining, 2))
            assert 22-1-4 == 17 and 4-1 < 4
    print('positive internal edge count, degrees, oriented deletions', *options[0], 2*len(allowed))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB elementary109.py')
    masks()
    seventeen()
    no_edge()
    linked()
