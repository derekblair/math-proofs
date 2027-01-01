"""Merge two ordered 18/33 ranges without repeating the first 128 inputs.

Each input prefix names a .log and .g file. Emit the distinct tables in
numerical order on stdout and the coverage counts on stderr.
"""
from heapq import merge
from itertools import groupby
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ranges96 import rows


def run(first, rest):
    stages = None
    lists = minima = tables = 0
    inputs = []
    for prefix, start, stop in ((first, 0, 128), (rest, 128, 8652)):
        log = Path(prefix + '.log').read_text().splitlines()
        if stages is None:
            stages = log[:-3]
            assert stages[-1] == '18 total 8652'
        assert stages == log[:-3] and log[-3] == f'range {start} {stop} of 8652'
        n, q, e, count, output, low, images = map(int, log[-2].split())
        assert (n, q, e, count) == (25, 18, 33, stop-start)
        assert output >= low >= images and log[-1] == f'25 total {images}'
        lists += output
        minima += low
        tables += images
        inputs.append(rows(prefix, images))
    unique = seen = 0
    for (_, line), group in groupby(merge(*inputs)):
        sys.stdout.buffer.write(line)
        seen += sum(1 for _ in group)
        unique += 1
    assert seen == tables
    print('18/33 inputs 8652 lists', lists, 'minimum', minima, 'tables', unique,
          'overlap', tables-unique, file=sys.stderr)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit(__doc__)
    run(*sys.argv[1:])
