"""Order 25 through a good six at 132 edges, conditional on numbered covers.

Use the 66-edge literals and the numbered 67.g from replay99.sh. The scan
of independent quadruples is few106.cpp. No search for rows of neighbors
on these tables is required. This checks the placement data and the
arithmetic of the reduction, leaving the numbering as a separate input.
"""
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from few106 import placement
from floor_extensions import vertices
from linked104 import tables66


def contacts(g, marks):
    # Deleting two marks and their rows preserves both blanks and the
    # complete labels of every remaining residual vertex. In particular
    # a singleton here was already private in the layer.
    groups = {a: [v for v, row in enumerate(g) if row & marks == 1 << a]
              for a in vertices(marks)}
    blanks = sum(1 << v for v, row in enumerate(g)
                 if not marks >> v & 1 and not row & marks)
    assert blanks.bit_count() == 2 and not any(g[v] & blanks for v in vertices(blanks))
    for group in groups.values():
        assert len(group) == 4
        assert all(sum(g[z] >> v & 1 for v in group) == 1 for z in vertices(blanks))

    # Index doubles by their two surviving marks. Measure both their
    # blank contacts h and the private edge count E on the same pair.
    pairs = {}
    for x, row in enumerate(g):
        if (row & marks).bit_count() < 2:
            continue
        a, b = vertices(row & marks)
        assert (a, b) not in pairs
        h = (row & blanks).bit_count()
        edges = sum(g[u] >> v & 1 for u in groups[a] for v in groups[b])
        pairs[a, b] = h, edges
    assert sorted(pairs.values()) == [(1, 7), (1, 7), (2, 4)]
    # The two outer pairs cover every mark, so the middle pair joins
    # them into a path. Check the required incidence at every mark.
    for a in groups:
        assert sum(a in pair and cost == (1, 7) for pair, cost in pairs.items()) == 1
    assert sum(h for h, _ in pairs.values()) == 4
    return pairs


def scan(exe, path):
    expected = {
        66: (b'21493 56589545 0 0 0',
             '17356cc7f418bfbe41f671174bd89dc0f335921c4f58891de4cf1ec8d21b3d10'),
        67: (b'613285 1574090642 0 0 318',
             'c78ea0e3356b6cacd2bb6c1d3328fed8d318457ea4f562e2d5215bc20e344925')}
    full = {}
    print('edges tables quadruples zero one two full scanner-sha256')
    for e, (counts, digest) in expected.items():
        with path.open('rb') as source:
            kw = {'input': tables66()} if e == 66 else {'stdin': source}
            raw = subprocess.check_output([exe, str(e)], **kw)
        lines = raw.splitlines()
        assert sha256(raw).hexdigest() == digest and lines.pop() == counts
        assert len(lines) == sum(map(int, counts.split()[2:]))
        for line in lines:
            table, mask = line.rsplit(b' ', 1)
            g, marks = tuple(map(int, table.split())), int(mask)
            if placement(g, marks) == (4, 4, 4, 4):
                assert e == 67 and table not in full
                full[table] = marks, contacts(g, marks)
        print(e, counts.decode(), len(full), digest, flush=True)
    assert len(full) == 9

    # Recover the zero-based input indices directly from the fixed stream.
    digest = sha256()
    indices = []
    print('table mask pairs(a,b) with (blank contacts, private edges)')
    with path.open('rb') as source:
        for i, line in enumerate(source):
            digest.update(line)
            match = full.pop(line.rstrip(), None)
            if match is not None:
                indices.append(i)
                marks, pairs = match
                print(i, marks, sorted(pairs.items()))
    assert not full and indices == [236398, *range(532643, 532648), 611175, 611176, 611178]
    assert digest.hexdigest() == '7be5f1b8a450c2d3237cc20b86b29770baefda8ddf50dfbd1e8eda7f7a478727'
    print('67.g', digest.hexdigest())


def arithmetic():
    # The two blanks have at most 16 contacts, at least twelve of them
    # private by §35. The placement already uses all four others. Every
    # deleted double therefore misses the blanks. Any other good six b
    # survives, since two sixes have union at most 12, and has an outer
    # partner meeting a blank. No deficient pair can pass through b.
    assert 2*8-6*2 == 4 and 6+6 < 38-25
    # §§912 and 928. At b use the order-25 floor 68, the order-26 floor
    # 76 and the order-27 floor 84. The five union sizes sum to 62.
    floors = {25: 68, 26: 76, 27: 84}
    unions = [us for us in combinations_with_replacement(range(11, 14), 5)
              if sum(us) == 5*6+(40-6)-2]
    assert unions == [(11, 12, 13, 13, 13), (12, 12, 12, 13, 13)]
    for us in unions:
        links = [floors[38-u]-(132+40-9*u) for u in us]
        assert links == list(us) and sum(links) == 62
    # One partner costs at least ten, the other eight, the remaining
    # three groups three each (§715). Each double has degree at most five
    # among the eight doubles (§929).
    price = (2+7+1)+8+3*3
    bound = 2*4*8+2*7
    assert price == 27 and 62+price-bound == 11
    for x, y in product(range(6), repeat=2):
        assert bound+x+y-price < 62
    print('outer incidences', 9*4, 'union patterns', len(unions),
          'minimum links', 62, 'maximum links with outer partner', bound+10-price)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit('usage: python3 -IB partner108.py /path/to/few106 /path/to/67.g')
    scan(*(Path(x).resolve() for x in sys.argv[1:]))
    arithmetic()
