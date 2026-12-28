"""Check the two trees, the transfer between cells and the sparse census."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from walk_limits import current as before
from triple_partitions import external_pass


def places():
    cutoff = [1, 3, 6, 9, 14, 18, 24]
    for order in (4, 5):
        for left in range(1, order):
            right = order-left
            kept = cutoff[6-left]+cutoff[6-right]-2
            for edges in range(1, left*right+1):
                bridges = 2*(left*right-edges)
                outside = 34-order-kept-bridges
                assert outside >= 2*edges-4
    # One block. Use the cost of any subset of the missed doubles.
    for b, m, missed in product((5, 6), (6, 8, 10), range(30)):
        if m > 4+missed or (m == 6 and missed):
            continue
        budget = 4*m+b-22
        assert any(16*k > 2*budget+k*k for k in range(1, missed+1))
    # A separate square. The crossing triple costs one extra unit.
    assert (4*6-2*8) + 4*2 + (8-4)+1 == 21
    # Contacts of four independent triples with the eights.
    for b, mass in [(5, 6), (6, 12)]:
        sevens = 20-2*b
        assert 34-b-sevens-mass//2 >= cutoff[4]
    print('one block excluded, square needs 21 units, independent four misses at least 14 eights')


def subsets(s):
    for n in range(len(s)+1):
        for part in combinations(sorted(s), n):
            yield set(part)


def trees():
    vertices = set(range(5))
    counts = Counter()
    extensions = Counter()
    for edges in combinations(combinations(range(5), 2), 3):
        def free(s):
            return all(x not in s or y not in s for x, y in edges)

        if any(free(s) for s in combinations(vertices, 4)):
            continue
        adj = [{y if v == x else x for x, y in edges if v in (x, y)} for v in range(5)]
        if any(adj[x] & adj[y] for x, y in edges):
            continue
        blocks = []
        remaining = vertices.copy()
        while remaining:
            side = {min(remaining)}
            other = set()
            for _ in vertices:
                other |= set().union(*(adj[x] for x in side))
                side |= set().union(*(adj[x] for x in other))
            assert not side & other
            blocks.append((side, other))
            remaining -= side | other
        shape = tuple(sorted(len(l | r) for l, r in blocks))
        assert shape in ((1, 4), (2, 3))
        counts[shape] += 1
        copies = []
        for pair in blocks:
            for side in pair:
                assert len(side) <= 2
                if len(side) == 2:
                    x, y = sorted(side)
                    assert len(adj[x] & adj[y]) == 1
                    copies.append(side)
        assert len(copies) == (2 if shape == (1, 4) else 1)
        # A sixth six has three independent neighbors. Recompute
        # the common-neighbor places left on each repeated side.
        for hit in subsets(vertices):
            if len(hit) != 3 or not free(hit):
                continue
            if any(len(adj[i]) == 3 for i in hit):
                continue
            extensions[shape] += 1
            if shape == (2, 3):
                assert copies[0] <= hit
                assert all(hit & (l | r) for l, r in blocks)
    assert counts == {(1, 4): 60, (2, 3): 30}
    assert extensions == {(1, 4): 180, (2, 3): 60}
    print('trees', sorted(counts.items()), 'independent triples for sixth six', sorted(extensions.items()))


def charges():
    for b in (5, 6):
        for n in range(11):
            if 2*n <= 2+b:
                assert n <= (3 if b == 5 else 4)
            if 4*n <= 2+b:
                assert n <= (1 if b == 5 else 2)
        for contacts in range(3):
            if 4*3 <= 2+b+2*contacts:
                assert contacts == 2
    for a, i in product(range(6, 9), range(4)):
        if a+i <= 9:
            u = 0 if i == 3 else 8-a
            assert (i == 2) <= u
            if i:
                assert 9+(i == 2) <= a+i+u
    # With a union of ten entries, write h for the sum of the
    # degrees and label sizes in it, j for spare loss outside it.
    for t, s, h, j in product(range(9), range(40, 45), range(70, 91), range(11)):
        if 252+2*s+18-2*h < 186:
            continue
        doubles = s+t-44
        if 90+doubles+j <= h+10:
            assert t+j <= 6
    # At six blanks each four-entry cell forces four doubles at its
    # endpoint. At most two have a single contact.
    for a, b in product(range(5), repeat=2):
        if 2+a > 4 or 3+b > 4:
            continue
        if (2+a == 4 and 2+b < 4) or (3+b == 4 and 2+a < 4):
            continue
        assert a+b <= 1
    print('single contacts at most 3 or 4, independent at most 1 or 2, shared at six blanks at most 1 on 2+3')


def marks():
    all_marks = set(range(6))
    triples = [set(v) for v in combinations(all_marks, 3)]
    doubles = [set(v) for v in combinations(all_marks, 2)]
    grids = crossings = 0
    for k, j in product(triples, repeat=2):
        if len(k & j) != 2:
            continue
        grids += 1
        cells = [k & j, all_marks-(k | j)]
        assert [v for v in doubles if not (v-k and v & k) and not (v-j and v & j)] in (cells, cells[::-1])
        # The isolated label is J. The exceptions all meet it.
        off = [d for d in doubles if not d & j and d-k and d & k]
        assert len(off) == 2
        for x, y in product(off, repeat=2):
            labels = [k, all_marks-k, x, y]
            bound = 3 + sum(3+len(set().union(*(v for v in labels if a in v))) for a in all_marks)
            if x == y:
                assert bound == 41
                continue
            crossings += 1
            assert bound == 43 and x | y == all_marks-j
            for d in doubles:
                if not d & x and not d & y:
                    assert d <= j
    assert (grids, crossings) == (180, 360)
    print('oriented grids', grids, 'ordered distinct crossings', crossings)


def current(e):
    for t, p, s in before(e):
        if e == 126 and s+2*t+p == 73:
            if (t >= 6 and s > 43) or (t >= 7 and t+s > 49):
                continue
        yield t, p, s


def census():
    source, external = [], []
    removed = {(6, 17, 44), (7, 15, 44), (7, 16, 43),
               (8, 13, 44), (8, 14, 43), (8, 15, 42)}
    assert all(map(external_pass, removed))
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == (removed if e == 126 else set())
        if e == 126:
            assert sum(s+2*t+p == 73 for t, p, s in new) == 15
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
    assert source == [328, 369, 293, 194, 91] and sum(source) == 1275
    assert external == [327, 367, 291, 193, 91] and sum(external) == 1269
    print('removed', sorted(removed))
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    places()
    trees()
    charges()
    marks()
    census()
