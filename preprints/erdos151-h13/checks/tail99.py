"""Merge the rest of 18/34 and compare reverse assignments range by range."""
import argparse
from heapq import merge
from itertools import groupby
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from full94 import digest
from merge99 import CORES
from ranges96 import rows

COUNT, STEP = 156000, 2000


def totals(d, start):
    span, line = (d/'tail'/f'{start}.log').read_text().splitlines()
    assert span == f'remaining 18/34 range {start} {start+STEP} of {COUNT}'
    a, b, c = (int(x) for x in line.split() if x.isdecimal())
    assert line == f'spoke checks {a} assigned lists {b} tables {c}' and c <= b <= a
    return a, b, c


def join(d, stop):
    assert digest(d/'1834.cores') == CORES[18][2]
    assert digest(d/'combined.g') == '5463bb42725a5f2800610c5a0fd20d2ac2b7e38d3f3eec90f64b2be2d345c6bb'
    assert 0 < stop <= COUNT and stop % STEP == 0
    parts = [rows(str(d/'combined'), 116804)]
    checks = assigned = emitted = 0
    for i in range(0, stop, STEP):
        a, b, c = totals(d, i)
        checks += a
        assigned += b
        emitted += c
        parts.append(rows(str(d/'tail'/str(i)), c))
    seen = unique = 0
    for (g, line), copies in groupby(merge(*parts)):
        sys.stdout.buffer.write(line)
        seen += sum(1 for _ in copies)
        unique += 1
    assert seen == emitted+116804
    print('remaining', stop, 'row tests', checks, 'assigned', assigned,
          'range outputs', emitted, file=sys.stderr)
    print('complete' if stop==COUNT else 'partial', 'inputs', 4573+stop,
          'assigned', 198066+assigned, 'tables', unique, 'overlap', seen-unique, file=sys.stderr)


def reverse(d):
    lines = (d/'all18.reverse').read_text().splitlines()
    six, section, last, *records, five, total = lines
    assert section == 'prefix 39514 leaf 35189 both 19111 covered 116804'
    assert last == 'extreme 142478 common 4 checked 198066'
    n = 198066
    for start, line in zip(range(0, COUNT, STEP), records, strict=True):
        _, b, _ = totals(d, start)
        assert line == f'remaining {start} {b}'
        n += b
    count = int(total.split()[1])
    assert six.startswith('18/34 inputs 160573 ') and six.endswith(f'lists {n} tables {count}')
    assert five.startswith('19/40 inputs 172534 ')
    assert int(total.split()[-1]) == n + int(five.split()[-3])
    assert (d/'all18.log').read_text().splitlines()[-1].startswith(
        f'complete inputs 160573 assigned {n} tables {count} overlap ')
    print(six, five, total, sep='\n')
    print('all', len(records), 'remaining range counts recovered')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder', type=Path)
    opts = p.add_mutually_exclusive_group()
    opts.add_argument('--stop', type=int, default=COUNT)
    opts.add_argument('--reverse', action='store_true')
    args = p.parse_args()
    if args.reverse:
        reverse(args.folder)
    else:
        join(args.folder, args.stop)
