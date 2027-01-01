"""Order 25 and 26 restoration tests with at most two blanks.

Use the numbered covers of §§160, 642–649, 679–685 and 926. These
external checks address placements and a six-row test, not coverage.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from endpoint100 import FAMILY, blanks
from few106 import check_rows, placement
from floor_extensions import vertices


def literals(e):
    if e == 73:
        source = (FAMILY/'RamseyPackTwentySix.lean').read_text()
        yield from re.findall(r'def mask26_73_(\d+) : List ℕ := \[([\d, ]+)\]', source)
        return
    name = 'outer' if e == 74 else 'table'
    for path in sorted(FAMILY.glob(f'RamseyLocal{e}Spoke[0-9]*.lean')):
        yield from re.findall(rf'def {name}(\d+) : Good [\w.]+ :=\s*⟨\[([\d, ]+)\]', path.read_text())


def order26():
    print('26 vertices: edges, tables, quadruples, counts by blanks')
    for e, count, hist in [(73, 62, (40,1498,65110,74662,45112)),
                           (74, 1625, (1797,142193,1744130,1903615,989664)),
                           (75, 23409, (254,108507,3528771,25612945,26280645,11850975))]:
        seen, counts = set(), Counter()
        for ix, raw in literals(e):
            i = int(ix)
            assert i not in seen
            seen.add(i)
            g = tuple(map(int, raw.split(',')))
            assert len(g) == 26 and sum(x.bit_count() for x in g) == 2*e
            for v, row in enumerate(g):
                assert 0 <= row < 1 << 26 and not row >> v & 1
                assert all(g[u] >> v & 1 and not g[u] & row for u in vertices(row))
            counts.update(blanks(g))
        assert len(seen) == count and max(seen)-min(seen)+1 == count
        assert counts == dict(enumerate(hist, 9-len(hist)))
        print(e, count, sum(hist), sorted(counts.items()), flush=True)


def order25(scan, path):
    with path.open('rb') as source:
        digest = sha256()
        for block in iter(lambda: source.read(2**20), b''):
            digest.update(block)
        assert digest.hexdigest() == '7be5f1b8a450c2d3237cc20b86b29770baefda8ddf50dfbd1e8eda7f7a478727'
        source.seek(0)
        raw = subprocess.check_output([scan, '67'], stdin=source)
    assert sha256(raw).hexdigest() == 'c78ea0e3356b6cacd2bb6c1d3328fed8d318457ea4f562e2d5215bc20e344925'
    lines = raw.splitlines()
    assert lines.pop() == b'613285 1574090642 0 0 318' and len(lines) == 318
    print('25/67 placements', sha256(raw).hexdigest(), flush=True)
    counts = {}
    for line in lines:
        *g, marks = map(int, line.split())
        sizes = placement(g, marks)
        # check_rows asserts every maximal row misses some seven and
        # EVERY compatible six misses a forbidden set on a larger subset.
        _, _, six, seven = check_rows(g)
        c = counts.setdefault(sizes, Counter())
        c.update(placements=1, with_six=int(six>0), six=six, seven=seven)
    print('private sizes, placements, with six, six packs, seven packs')
    for key, c in sorted(counts.items()):
        print(*key, ':', c['placements'], c['with_six'], c['six'], c['seven'])
    assert {key: (c['placements'], c['with_six'], c['six'], c['seven'])
            for key, c in counts.items()} == {
        (2,3,4,4): (21,0,0,0), (2,4,4,4): (35,0,0,0), (3,3,4,4): (84,16,1229,0),
        (3,4,4,4): (169,28,23444,155), (4,4,4,4): (9,2,6,0)}
    print('Six packs surviving the subset test: 0')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit('usage: python3 -IB windows107.py /path/to/few106 /path/to/67.g')
    order26()
    order25(*(Path(arg).resolve() for arg in sys.argv[1:]))
