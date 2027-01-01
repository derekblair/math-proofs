"""Replay the sequential certificates by subset independence numbers.

The ordering of the outputs matters. Recover it by sorting the complete
tuples of masks, with each tuple already in order by (size, mask).
Decode the target and positions directly from the emitted naturals.
"""
from ast import literal_eval
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut_replay import FAMILY, induced, search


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
    tests = {s: literal_eval(ns) for s, ns in re.findall(
        r'def tests([\d_]+) : List \(ℕ × ℕ\) := (\[.*?\])', text)}
    pieces = defaultdict(list)
    for tag, name, k, d, t, n, family, lo, hi in re.findall(
            r'theorem part([\d_]+) : NumberedBetween (\w+) (\d+) (\d+) (\d+) (\d+) (\w+) (\d+) (\d+)', text):
        key, index = tag.rsplit('_', 1)
        assert int(index) == len(pieces[key])
        assert f'apply verify_chunk (d := {int(d)-1}) tests{tag} codes{tag}' in text
        pieces[key].append((int(lo), int(hi), tag))
        if index == '0':
            jobs.append((name, k, d, t, n, family, key))
    tags = {tag for parts in pieces.values() for _, _, tag in parts}
    assert tags == set(tests)
    keys = {key for *_, key in jobs if key not in pieces}
    assert keys | {'codes'+tag for tag in tags} == set(codes)
    counts, images, empty = Counter(), {s: set() for s in groups}, 0
    for name, k, d, t, n, family, key in jobs:
        g = graphs[name]
        found = sorted(search(g, int(k), int(d), int(t)))
        empty += not found
        if key in pieces:
            parts = pieces[key]
            _, masks = induced(g)
            valid = {(a, a.bit_count()) for a in masks}
            assert parts[0][0] == parts[-1][1] == 0
            for i, (lo, hi, tag) in enumerate(parts):
                if i:
                    assert lo == parts[i-1][1] > parts[i-1][0]
                assert set(tests[tag]) <= valid
                part = [xs for xs in found if lo <= xs[0] and (not hi or xs[0] < hi)]
                assert len(part) == len(codes['codes'+tag]), tag
            values = [c for _, _, tag in parts for c in codes['codes'+tag]]
        else:
            values = codes[key]
        for rows, code in zip(found, values, strict=True):
            images[family].add(check(g, rows, int(n), groups[family], code))
            counts[int(k)+1] += 1
    assert len(jobs) == 428 and empty == 124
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
