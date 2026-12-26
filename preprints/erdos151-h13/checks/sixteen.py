"""Check the 16-vertex floor argument and the attaining Lean masks."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from floor_extensions import FLOORS, graphs, valid


def local_counts():
    # A degree-two root leaves order 13 and its neighbor sum is at
    # most five. A degree-two neighbor cannot keep degree three after
    # the deletion at the opposite root.
    assert 31 - FLOORS[4][13] == 5
    assert min(13 - 1 - q for q in range(len(FLOORS[3]))) == 4
    # For a degree-three root, two low neighbors cannot share it
    # since they would leave at least nine common nonneighbors.
    assert 16 - 2 - 3 - 3 + 1 == len(FLOORS[3])
    stars = [ds for ds in combinations_with_replacement(range(3, 6), 3)
             if ds.count(3) <= 1 and 31 - sum(ds) >= FLOORS[4][12]]
    assert stars == [(3, 4, 4)]
    assert 31 - sum(stars[0]) == 20
    cuts = graphs(4, 12, 20)
    assert len(cuts) == 1
    for g in cuts:
        assert valid(g, 4, 20)
        degrees = [m.bit_count() for m in g]
        assert min(degrees) == 3 and max(degrees) == 4
        for i, d in enumerate(degrees):
            if d == 3:
                assert sum(j == 4 for k, j in enumerate(degrees) if g[i] >> k & 1) <= 1
    # Test the local bound independently of the generated graph.
    for ds in combinations_with_replacement([3, 4], 3):
        if 20 - sum(ds) >= FLOORS[3][8]:
            assert ds.count(4) <= 1
    # Eight incidences on twelve vertices. At most two per label.
    labels = [ls for ls in combinations_with_replacement(range(3), 12) if sum(ls) == 8]
    assert all(ls.count(0) >= 4 and (ls.count(0) > 4 or max(ls) == 1) for ls in labels)
    print('degree-three stars', stars, 'tight cuts', len(cuts), 'label inventories', len(labels))


def contacts():
    # D has cap two and is triangle-free, hence has at most five
    # vertices. Test every graph on D and all rows hitting at most
    # one member of D per vertex. No restrictions between columns.
    tried = passed = 0
    for n in (4, 5):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            edges = {pair for k, pair in enumerate(pairs) if bits >> k & 1}
            if any(len(edges.intersection(combinations(triple, 2))) in (0, 3)
                   for triple in combinations(range(n), 3)):
                continue
            for p in (2, 3):
                for row in product(range(-1, n), repeat=p):
                    tried += 1
                    # D and the private row together have cap three.
                    # Among the four vertices forbidden by that cap,
                    # exactly one or two could be in D.
                    if any(1 + sum(y != a for y in row) > 3 for a in range(n)):
                        continue
                    if any(2 + sum(y not in ab for y in row) > 3
                           for ab in pairs if ab not in edges):
                        continue
                    assert (n, p) == (4, 2) and -1 not in row and row[0] != row[1]
                    passed += 1
    assert passed
    print('distant graphs with labeled contacts', tried, 'passed', passed)


def sharpness():
    assert not graphs(5, 16, 31)
    controls = graphs(5, 16, 32)
    assert len(controls) == 5
    src = (HERE.parents[2]/'lean/MathProofs/Erdos151/RamseyActiveExamples.lean').read_text()
    masks = src.split('bitGraph 16', 1)[1].split('[', 1)[1].split(']', 1)[0]
    g = tuple(map(int, re.findall(r'\d+', masks)))
    assert g in controls and len(g) == 16
    assert all(0 <= m < 1 << 16 and m.bit_count() == 4 and not m >> i & 1
               for i, m in enumerate(g))
    for i, j in combinations(range(16), 2):
        assert (g[i] >> j & 1) == (g[j] >> i & 1)
        assert not g[i] >> j & 1 or not g[i] & g[j]
    tried = 0
    for six in combinations(range(16), 6):
        tried += 1
        assert any(g[i] >> j & 1 for i, j in combinations(six, 2))
    assert tried == 8008
    print('cap five at order 16: 31 edges 0, 32 edges', len(controls), 'witness six-sets', tried)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    local_counts()
    contacts()
    sharpness()
