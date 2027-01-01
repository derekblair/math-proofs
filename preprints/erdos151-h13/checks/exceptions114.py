"""One price list on independent eights for both 132-edge exceptions.

The masks are independent even in the union. The bounds also hold on
every independent set of the intersection, so the same prices exclude
six rows throughout the interval between the two graphs.
"""
from ast import literal_eval
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pockets110 import ROOT, independent, maximal_rows, price


PRICES = [
    (4305595408, 8), (8556380160, 8), (8606728846, 13), (6445729056, 11),
    (827130368, 15), (8598333978, 8), (7117865056, 8), (1076941064, 5),
    (1451237896, 9), (2299023456, 9), (8591319065, 8), (178277380, 11),
    (4836499472, 8), (2399158404, 11), (8590037105, 8), (1359499784, 15),
    (1627488898, 13), (2166161696, 11), (1786776066, 4), (8593097741, 8),
    (2232516737, 7), (683674178, 7), (1075126552, 3), (77766785, 7),
    (4643095617, 6), (5905682704, 6), (6512837633, 7), (144727104, 6),
    (8594525220, 6), (1109403914, 5), (8592165170, 6),
]


def entries():
    src = (ROOT / 'RamseyCatalog113.lean').read_text()
    data = src.split('def special ', 1)[1].split(':=', 1)[1].split('def within ', 1)[0]
    for g, _ in literal_eval(data.strip()):
        yield g, 43, PRICES


def check():
    (a, b, ps), (c, _, _) = entries()
    common = [x & y for x, y in zip(a, c, strict=True)]
    union = [x | y for x, y in zip(a, c, strict=True)]
    assert len(ps) == len(dict(ps)) == 31
    assert all(w > 0 and 0 < m < 1 << 34 and m.bit_count() == 8 and
               all(not (m >> i & 1 and row & m) for i, row in enumerate(union))
               for m, w in ps)
    total = sum(w for _, w in ps)
    assert total == 257 < 6*b
    print('terms weight floor six-times-floor', len(ps), total, b, 6*b)
    print('table edges independent eights maximal minimum tight-maximal')
    for name, g in [('first', a), ('second', c), ('intersection', common)]:
        assert len(g) == 34 and all(0 <= x < 1 << 34 and not (x >> i & 1)
                                   for i, x in enumerate(g))
        for i, x in enumerate(g):
            for j, y in enumerate(g):
                assert (x >> j & 1) == (y >> i & 1)
                assert not (x >> j & 1 and x & y)
        edges = sum(map(int.bit_count, g)) // 2
        sets = list(independent(g, pool=(1 << 34) - 1))
        rows = set(maximal_rows(g))
        if g != common:
            assert edges == 132 and max(map(int.bit_count, sets)) == 8
            assert all(m in rows for m, _ in ps)
        minimum = min(price(x, ps) for x in sets)
        assert minimum == min(price(x, ps) for x in rows) >= b
        print(name, edges, len(sets), sum(x.bit_count() == 8 for x in sets),
              len(rows), minimum, sum(price(x, ps) == b for x in rows))


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:]:
        raise SystemExit('usage: python3 -IB exceptions114.py')
    check()
