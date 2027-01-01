"""Project the 20/44 trace emitted by cut108.cpp and check the Lean input."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import valid


def source(lines):
    records, counts = [], Counter()
    for row in lines:
        keyword, *record = row.split()
        assert keyword == 'marks'
        *g, mask = map(int, record)
        assert len(g) == 26 and valid(tuple(g), 7, 76)
        assert 0 <= mask < 1 << 26 and mask.bit_count() == 4
        assert g[25] == (1<<25)-(1<<20)
        assert sum((v & ((1<<20)-1)).bit_count() for v in g[:20]) == 88
        marked = [i for i in range(26) if mask >> i & 1]
        assert not any(g[i] & mask for i in marked)
        assert sum(not v & mask for v in g) == 6
        counts[sum(g[i].bit_count() for i in marked)] += 1
        records.append(f'({g}, {mask})')
    assert len(records) == 15 and counts == {26: 7, 27: 8}
    body = '[\n    ' + ',\n    '.join(sorted(records)) + ']'
    return body, counts


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--emit']):
        raise SystemExit('usage: python3 -IB trace113.py [--emit] < trace')
    data, counts = source(sys.stdin)
    if len(sys.argv) == 2:
        print(data)
    else:
        path = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151/RamseyTrace113.lean'
        assert path.read_text().split('def records : List (List ℕ × ℕ) :=\n', 1)[1].split('\n\n', 1)[0] == data
        print('20/44 trace matches Lean', sha256(data.encode()).hexdigest())
        print('incidences, multiplicities', sorted(counts.items()))
