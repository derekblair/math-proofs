"""Check adjacent ranges from priority99 and merge equal tables only.

The directory contains the .g and .log pair for each range, named by
its left endpoint. The upper endpoint is mandatory for partial streams.
"""
import argparse
from heapq import merge
from itertools import groupby
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from full94 import digest
from ranges96 import rows

CORES = {
    18: (34, 160573, '47efdc25dfb17f781137a3565a1b4ef8bccf062c8d4846783802580eeed09bc1'),
    19: (39, 10447, '14bcb3a8c52ea137dfd4fe5a76c0263eea4cab9a80c70d6cc84b3ea068527e71'),
}


def run(q, cores, folder, stop):
    e, count, checksum = CORES[q]
    assert digest(cores) == checksum
    stop = count if stop is None else stop
    assert 0 < stop <= count
    start = lists = assigned = tables = 0
    sources = []
    while start < stop:
        prefix = folder / str(start)
        span, totals = prefix.with_suffix('.log').read_text().splitlines()
        end = int(span.split()[3])
        assert start < end <= stop and span == f'{q}/{e} range {start} {end} of {count}'
        match = re.fullmatch(r'spoke checks (\d+) assigned lists (\d+) tables (\d+)', totals)
        hits, good, n = map(int, match.groups())
        assert n <= good <= hits
        sources.append(rows(str(prefix), n))
        print(span, hits, good, n, file=sys.stderr)
        lists += hits
        assigned += good
        tables += n
        start = end
    unique = seen = 0
    for (_, line), same in groupby(merge(*sources)):
        sys.stdout.buffer.write(line)
        seen += sum(1 for _ in same)
        unique += 1
    assert seen == tables
    print('complete' if stop == count else 'partial', 'inputs', stop, 'spoke checks', lists,
          'assigned', assigned, 'outputs', tables, 'distinct', unique,
          'overlap', tables-unique, file=sys.stderr)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('order', type=int, choices=CORES)
    p.add_argument('cores', type=Path)
    p.add_argument('folder', type=Path)
    p.add_argument('--stop', type=int)
    args = p.parse_args()
    run(args.order, args.cores, args.folder, args.stop)
