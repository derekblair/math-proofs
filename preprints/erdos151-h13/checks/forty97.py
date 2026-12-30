"""Rejoin and check the 19/40 priority stream.

Pass 1940-pre and 1940-next (the two restore94 prefixes), then any
additional priority97 prefixes in input order. Use --through to require
an explicit upper endpoint for partial runs. Output the distinct tables.
"""
import argparse
from collections import Counter
from heapq import merge
from itertools import groupby
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import vertices
from ranges96 import rows


def report(*args):
    print(*args, file=sys.stderr)


def minimum(g):
    degrees = list(map(int.bit_count, g))
    assert sum(degrees) == 136 and max(degrees) <= 7
    best = 0
    for i, (d, hood) in enumerate(zip(degrees, g, strict=True)):
        assert 0 <= hood < 1 << 25 and not hood >> i & 1
        cost = 68 + d*(d-5)
        for j in vertices(hood):
            assert g[j] >> i & 1 and not (g[j] & hood)
            cost -= degrees[j]
        assert cost >= 40
        if cost == 40:
            best |= 1 << i
    assert any(degrees[j] == 5 for j in vertices(best))
    if any(degrees[j] != 5 for j in vertices(best)):
        return 0
    assert best.bit_count() >= 6
    triple = False
    for i in vertices(best):
        left = best & ~g[i] & ~(1 << i)
        assert left.bit_count() >= 2
        if any(left & ~g[j] & ~(1 << j) for j in vertices(left)):
            triple = True
    assert triple
    return best.bit_count()


def original(prefix, count):
    for g, line in rows(prefix, count):
        if minimum(g):
            yield g, line


def run(prefixes, through):
    assert len(prefixes) >= 2
    stages = []
    streams = []
    for prefix, start, end, stats in zip(prefixes[:2], (0, 128), (128, 640),
                                         ((13454, 105, 92), (540971, 12105, 11223)), strict=True):
        log = Path(prefix + '.log').read_text().splitlines()
        if not stages:
            stages = log[:-3]
        assert stages == log[:-3] and stages[-1] == '19 total 172534'
        assert log[-3:] == [f'range {start} {end} of 172534',
                            f'25 19 40 {end-start} {stats[0]} {stats[1]} {stats[2]}',
                            f'25 total {stats[2]}']
        stream = list(original(prefix, stats[-1]))
        assert len(stream) == (5 if start else 0)
        streams.append(iter(stream))
    stop = 640
    lists = 0
    for prefix in prefixes[2:]:
        header, result = Path(prefix + '.log').read_text().splitlines()
        a, b = map(int, re.fullmatch(r'range (\d+) (\d+) of 172534', header).groups())
        assert a == stop and a < b <= 172534
        stop = b
        leaves, priority, outputs = map(int, re.fullmatch(
            r'spoke checks (\d+) priority lists (\d+) tables (\d+)', result).groups())
        assert leaves >= priority >= outputs
        lists += priority
        streams.append(rows(prefix, outputs))
        report(a, b, 'spoke checks', leaves, 'priority lists', priority, 'tables', outputs)
    assert stop == through
    counts = Counter()
    repeated = 0
    for (g, line), items in groupby(merge(*streams)):
        repeat = sum(1 for _ in items)
        repeated += repeat - 1
        n = minimum(g)
        assert n
        counts[n] += 1
        sys.stdout.buffer.write(line)
    report('19/40 inputs', stop, 'of 172534, priority lists starting at 640', lists,
           'distinct tables overall', sum(counts.values()), 'cross-range repetitions', repeated)
    report('minima per table', sorted(counts.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('prefixes', nargs='+')
    p.add_argument('--through', type=int, default=172534)
    args = p.parse_args()
    run(args.prefixes, args.through)
