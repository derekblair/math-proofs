"""Check Placed112.Bound 25 66 on the numbered tables of §§701–702.

The normalized stream uses the format of linked104.tables66. This scan checks
the tables themselves. Completeness of the family is a separate obligation.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys


FAMILY = Path(__file__).resolve().parents[3] / 'lean/MathProofs/Erdos151'
TABLE = re.compile(r'^def table(\d+) : Good Test66 :=\s*⟨\[([\d, ]+)\]', re.M)
STREAM = '0a8d2787d4717a9b8f5a92664616c3c7e2e15aca3d9eea7ec1dcfc0cf10c3366'
FULL = (1 << 25) - 1


def tables():
    files = sorted(FAMILY.glob('RamseyLocal66Spoke[0-9]*.lean'))
    assert len(files) == 1075
    digest = sha256()
    seen = set()
    for page, path in enumerate(files):
        assert path.name == f'RamseyLocal66Spoke{page:04d}.lean'
        for index, data in TABLE.findall(path.read_text()):
            assert int(index) == len(seen)
            g = tuple(map(int, data.split(',')))
            assert len(g) == 25 and g not in seen
            seen.add(g)
            digest.update((' '.join(map(str, g)) + '\n').encode())
            yield g
    assert len(seen) == 21493 and digest.hexdigest() == STREAM


def validate(g):
    assert sum(row.bit_count() for row in g) == 132
    for i, row in enumerate(g):
        assert 0 <= row <= FULL and not row >> i & 1
        for j in range(i):
            assert (row >> j & 1) == (g[j] >> i & 1)
            if row >> j & 1:
                assert not row & g[j]

    def has_set(pool, left):
        if not left:
            return True
        while pool.bit_count() >= left:
            i = pool.bit_length() - 1
            pool ^= 1 << i
            if has_set(pool & ~g[i], left - 1):
                return True
        return False

    assert not has_set(FULL, 8)


def scan(g, counts):
    # Each mask contains the nonneighbors strictly after its vertex.
    later = [FULL & ~row & (-2 << i) for i, row in enumerate(g)]
    degrees = [row.bit_count() for row in g]
    for a, bs in enumerate(later):
        while bs:
            b = bs.bit_length() - 1
            bs ^= 1 << b
            cs = later[a] & later[b]
            ab = g[a] | g[b]
            while cs:
                c = cs.bit_length() - 1
                cs ^= 1 << c
                ds = later[a] & later[b] & later[c]
                abc = ab | g[c]
                cost = degrees[a] + degrees[b] + degrees[c]
                while ds:
                    d = ds.bit_length() - 1
                    ds ^= 1 << d
                    # Independence puts all covered vertices outside the four.
                    blanks = 21 - (abc | g[d]).bit_count()
                    counts[blanks][cost + degrees[d]] += 1


def main():
    counts = [[0] * 29 for _ in range(22)]
    for g in tables():
        validate(g)
        scan(g, counts)
    totals = [sum(row) for row in counts]
    assert sum(totals) == 56589545 and totals[:4] == [0, 0, 0, 979]
    # Bound 25 66 requires at least 24 incidences. A placement would have 22.
    assert sum(counts[2][:24]) == 0
    print('External scan of RamseyLocal66Spoke0000–1074, tables 0–21492')
    print('Normalized adjacency stream SHA-256', STREAM)
    print('Distinct numbered triangle-free 25/66 tables of cap seven', 21493)
    print('Independent quadruples', sum(totals))
    print('Blank counts from zero through three', *totals[:4])
    print('Two blanks with cost 22, below 24, at least 24',
          counts[2][22], sum(counts[2][:24]), sum(counts[2][24:]))
    print('Three blanks by cost', [(i, n) for i, n in enumerate(counts[3]) if n])


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB marks25_113.py')
    main()
