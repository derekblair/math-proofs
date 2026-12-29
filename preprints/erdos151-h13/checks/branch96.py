"""Check the single-branch restoration, spoke search and positive tables.

Pass a prefix with .in, .log, .g, .out and .cnt files. These are the
seed stream, restoration diagnostics, numbered tables, accepted rows
and cumulative spoke counts respectively.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cover95 import check
from full94 import digest, repeat

# Digests are in file order. Counts include all eight-row sizes 54 to 56.
BRANCHES = {
    (18, 30): ((1, 14802, 14802, 1244), (12, 55, 67), 10, (
        'ae42cf53e5ef4725bb3afbdf4382e44d5345590d61355d6249a845c07efb1a91',
        'ac9783dacd1c25f957b1c3fbb74ce92b15bcff4befc76963f78258a559bf864d',
        '825232b46f537025c11e8d725fbf43d9291407cfe09dc2e165c3bf03fd2b63ec',
        '7f7e9a39be02d5e49680f0c9f2bf92e0ab84a3e8b390fb89d24bcdb9ea8799cd',
        'af2ffc30bb7b7a771fe4dae21ab48b3dd22ef56810f14c45a2cc889f316ac0bb')),
}


def verify(prefix):
    files = [Path(prefix + '.' + suffix) for suffix in ('in', 'log', 'g', 'out', 'cnt')]
    _, log, tables, rows, counts = files
    branch, end = log.read_text().splitlines()[-2:]
    n, q, c, *totals = map(int, branch.split())
    expected, final, copies, hashes = BRANCHES[q, c]
    assert tuple(map(digest, files)) == hashes
    assert n == 25 and tuple(totals) == expected
    total = totals[-1]
    assert end == f'25 total {total}'
    progress = [tuple(map(int, line.split())) for line in counts.read_text().splitlines()]
    assert [r[0] for r in progress] == list(range(4096, total, 4096))+[total]
    assert all(all(x <= y for x, y in zip(a, b, strict=True))
               for a, b in zip(progress, progress[1:]))
    assert progress[-1] == (total, *final)
    assert check(tables, rows, counts, control=False) == (copies, copies)
    repeat(tables, rows)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit(__doc__)
    verify(sys.argv[1])
