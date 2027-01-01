"""Collect enlarged 34-vertex images on the two reverse catalogues."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from enclosed113 import envelope, reverse, run, layouts, PAIRS, TABLE, ROWS, build, nine


def source():
    good, critical = {}, []
    with redirect_stdout(StringIO()):
        _, cuts = reverse()
        run(sorted(cuts), 67, envelope(), good)
        run(layouts(), 68, envelope(), good)
    assert len(good) == len(set(good.values())) == 39
    for rows in ROWS:
        g = build(TABLE, rows)
        tests = []
        for i,j in PAIRS:
            if g[i] >> j & 1:
                t = nine(g,i,j)
                assert t and len(set(t)) == 9
                tests.append(f'({i}, {j}, {t})')
        assert len(tests) == 132
        critical.append(f'({list(g)},\n    ['+',\n     '.join(tests)+'])')
    return ('def good : List (List ℕ) :=\n  ['+',\n   '.join(str(list(g)) for g in sorted(good.values()))
            +']\n\ndef special : List (List ℕ × List (P × P × List P)) :=\n  ['
            +',\n   '.join(critical)+']')


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--emit']):
        raise SystemExit('usage: python3 -IB catalog113.py [--emit]')
    data = source()
    if sys.argv[1:]:
        print(data)
    else:
        path = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151/RamseyCatalog113.lean'
        assert data in path.read_text()
        print('39 enclosed and two exceptional records match Lean',sha256(data.encode()).hexdigest())
