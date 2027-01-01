"""Audit the order-22 cuts directly from Lean, independently of tight22.py."""
from ast import literal_eval
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut_replay import FAMILY, induced, numbers, search, verify
from cut_tables import FLOORS, LIMITS
from interval_work import partitions, replay
from row_masks import excludes, walk
from six_rows import maximal_sets, pair_number


def lines():
    for e, a, b in [(58, 8, 74), (59, 10, 66), (60, 10, 66)]:
        assert (22-a)*2*e < 22*b
        cuts = []
        for d in range(7):
            q = 21-d
            if q >= LIMITS[5]:
                continue
            floor = 32 if e == 58 and q == 16 else FLOORS[5][q]
            for c in range(e+1):
                if floor <= c and 2*c <= 5*q and 2*(c+d*d) < a*d+b:
                    cuts.append((d, c))
        assert cuts == ([] if e == 58 else [(5, 31), (5, 32), (6, 25), (6, 26)])
        print('edges', e, 'line', a, b, 'cuts', cuts)


def graph(text, name, n, e):
    raw, = re.findall(rf'def {name} : List ℕ :=\s*(\[[\d, ]+\])', text)
    g = tuple(literal_eval(raw))
    assert len(g) == n and sum(a.bit_count() for a in g) == 2*e
    for i, a in enumerate(g):
        assert 0 <= a < 1 << n and not a >> i & 1
        for j, b in enumerate(g):
            assert a >> j & 1 == b >> i & 1
            if a >> j & 1:
                assert not a & b
    return g


def spokes(g, cap, d):
    """Compare the mask walk with maximal cliques in the complement."""
    rows = walk(g)
    assert sorted(rows) == sorted((a, a.bit_count()) for a in maximal_sets(g))
    tests = [a for a, s in rows if s == cap]
    masks = [sum(1 << i for i, b in enumerate(tests) if not a & b) for a, _ in rows]
    assert all(masks) and excludes(d, masks)
    best = pair_number(g, cap)
    assert best == 4 and not excludes(best, masks) and excludes(best+1, masks)
    print('order', len(g), 'maximal rows', len(rows), 'at cap', len(tests),
          'maximum compatible', best, 'excluded spokes', d)


def audit(text, jobs, name, g, e, c, target):
    d = 21-len(g)
    t = e-d-c
    tag = f'22_{e}_{name.removeprefix("graph")}'
    family = '[]' if e == 59 else '[tight22]'
    assert f'coversCuts {name} 5 {d} {t} 22 {family} orders{tag} = true' in text
    parts = jobs.pop((name, 5, d, t, ''))
    costs, leaves, _ = replay(g, 5, d, t, '', parts)
    assert max(costs) <= 200_000
    raw, = re.findall(rf'def tests{tag} : List \(ℕ × ℕ\) := (\[.*?\])', text)
    tests = literal_eval(raw)
    alpha, masks = induced(g)
    assert alpha[-1] == 5 and set(tests) <= {(x, x.bit_count()) for x in masks}
    pairs = sorted(search(g, 5, d, t, pairs_only=True))
    assert len(pairs) == leaves
    passed = [xs for xs in pairs if all(s+sum(not x & a for x in xs) <= 6 for a, s in tests)]
    assert passed == sorted(search(g, 5, d, t))

    block, = re.findall(rf'def orders{tag} : List Record :=\s*(.*?)\n\n', text, re.S)
    records = re.findall(r'\(\[([\d, ]+)\], tight22, \[([^\]]+)\]\)', block)
    assert block.count('([') == len(records)
    assert e == 60 or block == '[]'
    rows = [numbers(raw) for raw, _ in records]
    assert rows == passed
    for xs, (_, slots) in zip(rows, records, strict=True):
        verify(g, xs, target, slots)
    for i, (lo, hi) in enumerate(parts):
        assert f'chunk {name} 5 {d-1} {t} {lo} {hi} tests{tag} =' in text
        assert f'(recordsBetween orders{tag} {lo} {hi}).map Prod.fst' in text
        assert f'(Recorded {name} 22 {family} orders{tag}) {lo} {hi} :=' in text
        assert f'record_chunk sub{tag} tuples{tag}_{i} ' in text
    return costs, leaves, len(tests), len(rows)


def main():
    lines()
    text = (FAMILY/'RamseyExact22.lean').read_text()
    base = (FAMILY/'RamseyCutFive.lean').read_text()
    tight = (FAMILY/'RamseyTightOrders.lean').read_text()
    target = graph(text, 'tight22', 22, 60)
    spokes(graph(tight, 'tight15', 15, 25), 5, 6)
    spokes(target, 6, 5)
    jobs = partitions(text)
    assert len(jobs) == text.count('def orders') == text.count('def tests') == 24
    print('edges order searches intervals peak_search peak_interval pair_leaves tests numberings')
    for q, c, count in [(15, 26, 7), (16, 32, 5)]:
        raw, = re.findall(rf'def group{q}_{c} : Family := \[([^\]]+)\]', base)
        group = {name: graph(base, name, q, c) for name in raw.split(',')}
        assert len(set(group.values())) == len(raw.split(',')) == count
        for e in (59, 60):
            costs, leaves, tests, records = zip(*(audit(text, jobs, name, g, e, c, target)
                                                 for name, g in group.items()))
            assert sum(records) == (0 if e == 59 else 2 if q == 15 else 4)
            print(e, q, count, sum(map(len, costs)), max(map(sum, costs)),
                  max(map(max, costs)), sum(leaves), sum(tests), sum(records))
    assert not jobs


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
