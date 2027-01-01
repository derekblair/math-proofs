"""Seven enlarged rows on the 25-vertex tables at 66 edges.

The table gives the row excluded by the extra signature check (zero
when unused) and the independent sets killing the remaining packings.
Two tables require a forced-entry count and a test at equality. Run this script
on the stdout of signatures66.cpp in C locale filename order.
"""
import argparse
from collections import Counter
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import independent_sets, vertices
from seven_extensions import maximal, avoiding

SCREENS = {
    211: (0, [(27267264, 6), (19927108, 6)]),
    224: (0, [(27529280, 6)]),
    249: (0, [(22053377, 6)]),
    256: (0, [(21053953, 6)]),
    267: (0, [(29392961, 6)]),
    270: (0, [(23105664, 6), (18976772, 6)]),
    280: (0, [(23367680, 6)]),
    281: (0, [(21561409, 6)]),
    2372: (1955, [(1245260, 6)]),
    2373: (1955, [(1245260, 6)]),
    2376: (1955, [(2293836, 6)]),
    2377: (1955, [(2293836, 6)]),
    7614: (2917, [(6504450, 6)]),
    7615: (3013, [(2143240, 6)]),
    10083: (0, [(1597698, 6)]),
    10084: (6485, [(8568962, 6)]),
    10085: (6453, [(21053506, 6)]),
    10218: (0, [(2245892, 6)]),
    10224: (3413, [(21020802, 6)]),
    10226: (6453, [(8601666, 6)]),
    10521: (0, [(2191364, 6)]),
    14034: (8875, [(6312964, 6)]),
    14161: (3685, [(2371720, 6)]),
    14168: (6485, [(4374658, 6)]),
    14169: (3013, [(2143240, 6)]),
    14170: (5461, [(9748482, 6)]),
    14171: (1989, [(2144264, 6)]),
    14245: (8875, [(5313540, 6)]),
    14246: (8875, [(9475076, 6)]),
    14250: (17579, [(6363140, 6)]),
    14380: (3669, [(10797058, 6)]),
    14383: (3429, [(8863746, 6)]),
    14384: (6453, [(4407362, 6)]),
    14385: (2917, [(667784, 6)]),
    14393: (5461, [(9027586, 6)]),
    14394: (1989, [(2144264, 6)]),
    14766: (6453, [(25247810, 6)]),
    14767: (3413, [(17088642, 6)]),
    14768: (3413, [(9027586, 6)]),
    15001: (6819, [(17974276, 6)]),
    15002: (6931, [(1704136, 6)]),
    15014: (6931, [(16851112, 6)]),
    15015: (6547, [(1507400, 6)]),
    16376: (6819, [(17449988, 6)]),
    16377: (6931, [(1384584, 6)]),
    16747: (4195667, [(8653444, 6)]),
    16748: (4195539, [(8554508, 6)]),
    16749: (4196107, [(403524, 6)]),
    16750: (4195723, [(8587332, 6)]),
    16755: (2099499, [(1122884, 6)]),
    16756: (2099499, [(1376452, 6)]),
    16757: (2099403, [(1245732, 6)]),
    16758: (2099403, [(1245732, 6)]),
    18026: (0, [(2662658, 6)]),
    19013: (8875, [(5264388, 6)]),
    19175: (8875, [(17863684, 6)]),
    19176: (8875, [(17863684, 6)]),
    19205: (8875, [(5264388, 6)]),
    19206: (17579, [(5314564, 6)]),
    19207: (17579, [(5314564, 6)]),
    19283: (8875, [(10507268, 6)]),
    19286: (17579, [(17340420, 6)]),
    19508: (6563, [(4801028, 6)]),
    19509: (6931, [(5316744, 6)]),
    19560: (6203, [(1188228, 6)]),
    19561: (6235, [(1188004, 6)]),
    19566: (3243, [(208964, 6)]),
    19567: (3243, [(16912964, 6)]),
    19581: (3243, [(1445956, 6)]),
    19582: (3179, [(1184516, 6)]),
    20654: (3243, [(2425412, 6)]),
    20655: (3243, [(2367812, 6)]),
    20708: (6315, [(361540, 6)]),
    20709: (6315, [(361540, 6)]),
    20747: (6315, [(361540, 6)]),
    20749: (6315, [(361540, 6)]),
}


def proof(i, loop, best):
    if not loop and best < 7:
        assert i not in SCREENS and i not in (19166, 19167)
        return '.inl (by decide +kernel)'
    if i == 19166:
        old = '.inr (.inr rfl)'
    elif loop:
        old = '.inr (.inl (by decide +kernel))'
    else:
        old = '.inl (by decide +kernel)'
    if i in SCREENS:
        row, tests = SCREENS[i]
        assert bool(row) == bool(loop)
        guard = '(.inr (by decide +kernel))' if row else '(.inl rfl)'
        price = f'screened66 {row} {tests} {guard} (by decide +kernel) (by decide +kernel)'
    else:
        assert i in (19166, 19167)
        price = 'Recheck95.of_all (by decide +kernel)'
    return f'.inr ⟨{old}, {price}⟩'


def pack(tags, n):
    assert all(tags)
    tails = [sum(1 << j for j in range(i+1, len(tags)) if not t & tags[j])
             for i, t in enumerate(tags)]

    def visit(pool, d):
        if d == 0:
            yield ()
        elif pool.bit_count() >= d:
            for i in vertices(pool):
                for rest in visit(pool & tails[i], d-1):
                    yield (i,)+rest

    yield from visit((1 << len(tags))-1, n)


def screen(i, g, stats):
    from floor129 import force
    sets = independent_sets(g, 7)
    masks = sorted(m for ss in sets for m in ss if maximal(g, m))
    tags = list(avoiding(masks, sets[7], 25))
    row, tests = SCREENS.get(i, (0, []))
    if row:
        assert masks[tags.index(0)] == row
        more = sets[7]+[m for m in sets[6] if not row & m]
        # Retain the same row as an option when testing the remaining six.
        assert not any(pack(list(avoiding(masks, more, 25)), 6))
        masks.remove(row)
        tags.remove(0)
        stats['loops'] += 1
    assert all(m in sets[k] for m, k in tests)
    stats['witnesses'] += len(tests)
    costs = Counter()
    witnesses = []
    for ids in pack(tags, 7):
        xs = [masks[j] for j in ids]
        stats['packings'] += 1
        if tests:
            assert any(k+sum(not m & x for x in xs) > 8 for m, k in tests)
        else:
            need = force(xs, sets)
            if need is not None:
                # force() has eight slots. Only seven rows were selected.
                assert len(need) == 8 and need[-1] == 0
                exact = need[:7]
                price = sum(m.bit_count() for m in exact)
                costs[price] += 1
                if price == 44:
                    assert force(exact, sets) is None
                    misses = [z for z in sets[3] if sum(not z & m for m in exact) >= 6]
                    assert misses
                    witnesses.append(min(misses))
    if not tests:
        assert costs == ({44: 3, 45: 49, 46: 17, 47: 3} if i == 19166 else {45: 16})
        assert not row and min(costs) > 43
        assert len(witnesses) == costs[44]
        if witnesses:
            source = (Path(__file__).resolve().parents[3] / 'lean/MathProofs/Erdos151'
                      / 'RamseyRecheck95.lean').read_text()
            assert sorted(witnesses) == [1115136, 2130176, 16787456]
            assert (str(sorted(witnesses)).replace(' ', '')+'.contains z.1') in source
            print('triple witnesses for 44', sorted(witnesses))
        stats.update(costs)
        print('table', i, 'forced entries', sorted(costs.items()), flush=True)


def run(path):
    from cut66 import FAMILY
    data = {int(i): (int(loop), int(best)) for i, loop, best in
            re.findall(r'^candidate (\d+) (\d+) (\d+)$', path.read_text(), re.M)}
    assert data.keys() == SCREENS.keys() | {19166, 19167}
    stats = Counter()
    n = 0
    for p in sorted(FAMILY.glob('RamseyLocal66Spoke[0-9]*.lean')):
        for i, line, values in re.findall(
                r'def table(\d+) : Good Test66 :=\n(  ⟨\[([\d, ]+)\], .*⟩)', p.read_text()):
            assert int(i) == n
            g = tuple(map(int, values.split(',')))
            check = proof(n, *data.get(n, (0, 6)))
            assert line == f'  ⟨{list(g)}, {check}⟩'
            if n in data:
                screen(n, g, stats)
            n += 1
    assert n == 21493 and len(data) == 78
    assert stats == {'packings': 106863, 'loops': 64, 'witnesses': 78,
                     44: 3, 45: 65, 46: 17, 47: 3}
    print('tables', n, 'tested further', len(data), 'empty signatures excluded', stats['loops'])
    print('seven-row packings', stats['packings'], 'tables refuted', len(SCREENS),
          'witnesses', stats['witnesses'], 'live', sum(stats[k] for k in range(44, 48)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('signatures', type=Path)
    run(parser.parse_args().signatures)
