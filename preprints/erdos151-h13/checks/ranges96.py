"""Reassemble a single complete 25/68 stream from adjacent input ranges.

Pass the unsliced file prefix followed by range prefixes in input order.
Each prefix names .log and .g files. Tables are compared numerically and
only exact duplicates are coalesced. The last comparison is byte for byte.
"""
from heapq import merge
from itertools import groupby
from pathlib import Path
import sys


def rows(prefix, expected):
    count = 0
    last = ()
    with open(prefix + '.g', 'rb') as f:
        for line in f:
            nums = tuple(map(int, line.split()))
            assert len(nums) == 25 and nums > last
            last = nums
            count += 1
            yield nums, line
    assert count == expected


def verify(full, parts):
    stages = Path(full + '.log').read_text().splitlines()
    n, q, c, count, generated, minimal, total = map(int, stages[-2].split())
    assert n == 25 and stages[-1] == f'25 total {total}'
    start = lists = low = images = 0
    streams = []
    for prefix in parts:
        log = Path(prefix + '.log').read_text().splitlines()
        assert log[:-3] == stages[:-2]
        tag, first, last, of, length = log[-3].split()
        assert (tag, int(first), of, int(length)) == ('range', start, 'of', count)
        assert start < int(last) <= count
        order, v, e, used, choices, minima, distinct = map(int, log[-2].split())
        assert (order, v, e, used) == (n, q, c, int(last)-start)
        assert log[-1] == f'25 total {distinct}' and distinct <= minima <= choices
        lists += choices
        low += minima
        images += distinct
        streams.append(rows(prefix, distinct))
        start = int(last)
    assert (start, lists, low) == (count, generated, minimal)
    source = merge(*streams)
    seen = unique = 0
    with open(full + '.g', 'rb') as stream:
        for (_, line), group in groupby(source):
            assert stream.readline() == line
            seen += sum(1 for _ in group)
            unique += 1
        assert not stream.read(1)
    assert (seen, unique) == (images, total)
    print(q, c, 'inputs', count, 'lists', lists, 'minimum', low,
          'tables', total, 'cross-range repetitions', images-total)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) < 4:
        raise SystemExit(__doc__)
    verify(sys.argv[1], sys.argv[2:])
