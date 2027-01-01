"""Identify all 18/34 cores with a leaf and check their restored union."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from full94 import digest
from merge99 import CORES
from ranges96 import rows


def check(folder):
    cores = folder / '1834.cores'
    assert digest(cores) == CORES[18][2]
    runs = []
    with cores.open('rb') as f:
        for i, line in enumerate(f):
            degrees = [int(x).bit_count() for x in line.split()]
            assert len(degrees) == 18 and sum(degrees) == 68 and min(degrees) > 0
            if min(degrees) == 1:
                if not runs or runs[-1][1] != i:
                    runs.append([i, i])
                runs[-1][1] += 1
    assert i+1 == 160573 and runs == [[0, 23], [148637, 148644], [151654, 151668], [153688, 153706]]
    prefix = dict(rows(str(folder / '1834'), 36008))
    leaves = {}
    total = owned = tables = 0
    for start, end in runs:
        path = folder / 'low' / str(start)
        span, line = path.with_suffix('.log').read_text().splitlines()
        assert span == f'18/34 range {start} {end} of 160573'
        a, b, c = (int(x) for x in line.split() if x.isdecimal())
        assert line == f'spoke checks {a} assigned lists {b} tables {c}'
        data = dict(rows(str(path), c))
        if not start:
            assert data.items() <= prefix.items() and b == 19111
        total += a
        owned += b
        tables += c
        leaves.update(data)
    assert (total, owned, tables, len(leaves)) == (3995472, 35189, 23041, 22996)
    print('leaf inputs 62 spoke checks', total, 'assigned', owned, 'outputs', tables,
          'distinct', len(leaves), file=sys.stderr)
    union = prefix | leaves
    assert len(union) == 40812
    print('intersection', len(prefix)+len(leaves)-len(union), 'union', len(union), file=sys.stderr)
    for g in sorted(union):
        sys.stdout.buffer.write(union[g])


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('use leaf99.py scratch > scratch/both.g')
    check(Path(sys.argv[1]))
