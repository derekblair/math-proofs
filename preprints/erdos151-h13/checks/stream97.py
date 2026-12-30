"""Independently reconstruct the priority, low and remaining streams for 18/33.

Pass the new directory and the prefix of the earlier 128-input sample.
Emit the intersection of the low stream with the sample on standard output
so its contribution can be subtracted when totaling enlarged lists.
"""
from collections import Counter
from contextlib import ExitStack
from pathlib import Path
import sys


def check(folder, sample):
    counts = Counter()
    lows = Counter()
    last = ()
    with ExitStack() as stack:
        def source(path):
            return stack.enter_context(path.open('rb'))

        tables, kept, low, rest = (source(folder / ('1833.' + end))
                                  for end in ('g', 'filtered', 'low', 'rest'))
        before = source(sample.with_suffix('.filtered'))
        current = before.readline()
        for line in tables:
            g = tuple(map(int, line.split()))
            assert len(g) == 25 and last < g
            last = g
            degrees = tuple(map(int.bit_count, g))
            assert sum(degrees) == 136
            # Half of the score in Section 800.
            minimum = few = 0
            for row, d in zip(g, degrees):
                cost = 68 + (d-5)*d
                while row:
                    cost -= degrees[row.bit_length()-1]
                    row ^= 1 << (row.bit_length()-1)
                assert cost >= 39
                if cost == 39:
                    minimum |= 1 << d
                few += cost <= 40
            assert minimum in (64, 96, 192, 224)
            counts[minimum] += 1
            if minimum >= 128:
                continue
            assert kept.readline() == line
            lows[few] += 1
            if few <= 8:
                assert low.readline() == line
            if line == current:
                if few <= 8:
                    sys.stdout.buffer.write(line)
                    counts['overlap'] += 1
                current = before.readline()
            elif few > 8:
                assert rest.readline() == line
                counts['rest'] += 1
        assert not current and not kept.read(1) and not low.read(1) and not rest.read(1)
    assert counts == {64: 755727, 96: 4466645, 192: 71, 224: 1792, 'overlap': 4190, 'rest': 4856436}
    hist = (folder / '1833.hist').read_text().splitlines()
    assert [x for x in hist if x.startswith('low ')] == [
        f'low {k} tables {n}' for k, n in sorted(lows.items())]
    assert [x for x in hist if not x.startswith('low ')] == (
        folder / '1833.priority').read_text().splitlines()
    assert sum(lows.values()) == 5222372 and sum(v for k, v in lows.items() if k <= 8) == 257475
    print(counts, sorted(lows.items()), file=sys.stderr)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit(__doc__)
    check(*map(Path, sys.argv[1:]))
