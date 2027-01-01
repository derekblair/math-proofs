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
    (19, 37): ((11, 333306, 333306, 213430), (50, 858, 0), 0, (
        '49009e36abf59483565acb16367c927cbe80666da588761706199d97d2819b78',
        '86e68a0a3c0f5b202fb0acb124105c3b85243e8f1c5b79ac838e940b66189fed',
        '008758527f629fd662630878e48ced9a51bc4e768b56091ba0b011d8a39e6549',
        'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
        'b9d064e6ed471a6cdae5c354e57a5983c8fbfb1fc57f1703868024b381b44852')),
    (20, 44): ((15, 523952, 1963, 1261), (0, 0, 0), 0, (
        'b2a971c09334b40bfe4c70022dc74144a40494a6ab7f4a5f5d9c7bb89758e9a6',
        'd86f33f8175419d4529a755626a7e3c2d9af1b15b58e12c03e50c8b91fd5dd13',
        'd11411bd5957d3808d004ba3571bda88d877547efbb920dd1034b2e8a7a8ac5f',
        'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
        '46017c0bb69eaf814382729a595a1f584805f6c8c3c49ac477f5ef904eb52d89')),
    (18, 31): ((15, 459240, 459216, 202395), (20, 46, 60), 5, (
        'dbe1b4dd9dba92cf08c51eb3b75769ffb53b541dde80231a2fa0e922d38b1833',
        '6c657b1b680c20ddd7b88eb5b6a22711f3d128f31042e58e10ac849e5543305d',
        '33442bd26dabcc4e3c506e76d4f5f5e87c62d9a20482d6eaa8ad76abab407676',
        '97be4a16b73466b2d1305a43110716f71b578e08f1b4c587c944a612898e3edf',
        '647ce55692862b367cdb6e3e52c44a4b04b20e965a57edb14642d4fa98e0b9c5')),
}


SCORE76 = {
    (18, 32): ((382, 6012541, 5642541, 2739662), (3277, 240052, 25), 5, (
        '49ddc0f437193b43a8532d680b8aff9c2906ecc27ffca3c0cc366aabb916f74f',
        '6cc9c8735e0df0cec0c9e4fc47aa04e75dca2c8c63d20fe2dcb080f37ac2099a',
        '3d0107b1baa01124a7fdc8b7682261ecbe50aae9de9430ad9df5247960026d2f',
        '3f95a85835daafc1af6748d42b9eb91cbcfce3edecb5fdc772fc05aa4eb947cc',
        '70ffd6303bd00a1196af12573e9e2f7e52afe169bf4bc732fcf0acd9288201dd')),
    (19, 38): ((417, 5051705, 4824662, 3172796), (14562, 6352317, 0), 0, (
        '0ad28b2e0d20415d498ada7fd4d7d85ac817742d41f1216530aa5b6a83b4d83a',
        '2c742b95a8e2cc13645e5e3412f8fea4f937496886ea18e0874d52b44b28a4a0',
        '2f0de7bce4434b079befae669685f1f01c69fe64e4f0a736fd2d8768f286e8f7',
        'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
        '868362d1284a85c68913e954a5e76d936141e12222ddb6552904d737c2ae2d07')),
}


def verify(prefix):
    files = [Path(prefix + '.' + suffix) for suffix in ('in', 'log', 'g', 'out', 'cnt')]
    _, log, tables, rows, counts = files
    branch, end = log.read_text().splitlines()[-2:]
    n, q, c, *totals = map(int, branch.split())
    expected, final, copies, hashes = (BRANCHES | SCORE76)[q, c]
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
