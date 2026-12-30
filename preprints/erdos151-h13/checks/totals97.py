"""Check full 18/33 spoke coverage after stream97.py.

Usage: totals97.py directory prefix-of-earlier-sample
The prefix is the one used with stream97.py, e.g. previous/1833-pre.
"""
from hashlib import sha256
from pathlib import Path
import sys


def count_tables(path, stream=None):
    digest = sha256()
    count = 0
    with path.open('rb') as file:
        while block := file.read(1 << 20):
            if stream is not None:
                assert stream.read(len(block)) == block
            digest.update(block)
            count += block.count(b'\n')
    print(path.name, digest.hexdigest(), count)
    return count


def results(prefix, length):
    n = candidates = lists = 0
    for line in Path(str(prefix) + '.cnt').read_text().splitlines():
        new, x, y, actual = map(int, line.split())
        assert new == min(n + 4096, length) and new > n
        assert 0 <= x - candidates <= min(new - n, y - lists)
        assert not actual, (prefix, line)
        n, candidates, lists = new, x, y
    assert n == length and not Path(str(prefix) + '.out').read_bytes()
    print('tables, with enlarged lists, lists, actual', n, candidates, lists, 0)
    return candidates, lists


def check(folder, previous):
    a = count_tables(previous.with_suffix('.filtered'))
    b = count_tables(folder / '1833.low')
    c = count_tables(folder / 'overlap')
    assert (a, b, c) == (112651, 257475, 4190)
    totals = [results(previous, a), results(folder / '1833', b)]
    assert results(folder / 'overlap', c) == (0, 0)
    total = a + b - c
    with (folder / '1833.rest').open('rb') as stream:
        for j in range(10):
            path = folder / f'range-{j:02}'
            length = count_tables(path, stream)
            assert length == min(500000, 5222372 - total)
            totals.append(results(path, length))
            total += length
        assert not stream.read(1)
    assert total == 5222372
    print('18/33 priority', total, 'with enlarged lists', sum(x for x, _ in totals),
          'lists', sum(y for _, y in totals), 'actual', 0)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit(__doc__)
    check(*map(Path, sys.argv[1:]))
