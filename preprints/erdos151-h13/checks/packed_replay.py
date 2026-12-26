"""Replay the sequential certificates by subset independence numbers.

The ordering of the outputs matters. Recover it by sorting the complete
tuples of masks, with each tuple already in order by (size, mask).
Decode the target and positions directly from the emitted naturals.
"""
from collections import Counter
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut_replay import FAMILY, search


def check(g, rows, n, group, code):
    target = group[code & 1023]
    q = len(g)
    assert len(target) == n == q + 1 + len(rows)
    order = [(code >> (10 + 5*i)) & 31 for i in range(n)]
    assert sorted(order) == list(range(n))
    assert not code >> (10 + 5*n)
    # Fill in all source incidences from the cut and the row masks.
    adj = list(g) + [m | (1 << (n-1)) for m in rows] + [((1 << len(rows))-1) << q]
    for i in range(q):
        for j, m in enumerate(rows, q):
            adj[i] |= ((m >> i) & 1) << j
    for i, x in enumerate(order):
        assert target[i] == sum(((adj[x] >> y) & 1) << j for j, y in enumerate(order))
    return target


def main():
    names = ('TightOrders', 'CutSmall', 'CutFive', 'PackSmall', 'PackFirst',
             'PackFifteen', 'PackTwenty', 'PackFourteen', 'PackNineteen', 'PackLower')
    text = '\n'.join((FAMILY/f'Ramsey{name}.lean').read_text() for name in names)
    graphs = {s: tuple(map(int, row.split(','))) for s, row in re.findall(
        r'def ((?:mask|graph|tight)[\d_]+) : List ℕ :=\s*\[([\d, ]+)\]', text)}
    groups = {tag: [graphs[g.strip()] for g in masks.split(',') if g] for tag, masks in re.findall(
        r'def (family[\d_]+) : Family :=\s*\[([^\]]*)\]', text)}
    codes = {s: [int(c) for c in ns.split(',') if c] for s, ns in re.findall(
        r'def (codes[\d_]+) : List ℕ :=\s*\[([\d,\s]*)\]', text)}
    jobs = re.findall(r': verify (\w+) (\d+) (\d+) (\d+) (\d+) (\w+) (\w+) = true', text)
    assert len(jobs) == len(codes) and {j[-1] for j in jobs} == set(codes)
    counts, images, empty = Counter(), {s: set() for s in groups}, 0
    for name, k, d, t, n, family, key in jobs:
        g = graphs[name]
        found = sorted(search(g, int(k), int(d), int(t)))
        assert len(found) == len(codes[key]), key
        empty += not found
        for rows, code in zip(found, codes[key], strict=True):
            images[family].add(check(g, rows, int(n), groups[family], code))
            counts[int(k)+1] += 1
    assert counts == {3: 1, 4: 213, 5: 11838, 6: 41447}
    for name, group in groups.items():
        assert len(group) == len(images[name]) and images[name] == set(group)
    print('packed searches', len(jobs), 'empty', empty, 'numberings', sum(counts.values()),
          'by cap', sorted(counts.items()))
    print('targets', sorted((name, len(gs)) for name, gs in groups.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
