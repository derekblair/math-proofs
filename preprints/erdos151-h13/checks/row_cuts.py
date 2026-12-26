"""Exercise the supporting lines and rooted coverage of the 89 masks.

Use the five original order/edge pairs from Section 129. Read the
candidate list directly from the nine Lean batches before checking every
result of the separate rooted extension search up to renumbering.
"""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from floor_extensions import FLOORS, canonical, extensions, graphs, valid

LINES = {(19, 36): (6, 50), (20, 43): (8, 52), (20, 44): (6, 62),
         (21, 50): (8, 62), (21, 51): (10, 54), (21, 52): (9, 60)}


def read_masks():
    folder = HERE.parents[2]/'lean/MathProofs/Erdos151'
    data = set()
    for i in range(9):
        source = (folder/f'RamseyRowBatch{i:02}.lean').read_text()
        for row in re.findall(r'def core\d+ : List ℕ :=\s+\[([\d, ]+)\]', source):
            data.add(tuple(map(int, row.split(','))))
    assert len(data) == 89
    return data


def main():
    data = read_masks()
    hits = set()
    small = {}
    cases = 0
    for (n, e), (a, b) in LINES.items():
        assert (n-a)*(2*e) < n*b
        for d in range(7):
            q = n-1-d
            if q >= 18:
                continue
            first = FLOORS[5][q]
            stop = max(first, (a*d+b+1)//2-d*d)
            assert a*d+b <= 2*stop+2*d*d
            for f in range(first, stop):
                cases += 1
                seen = set()
                roots = graphs(5, q, f)
                small[q, f] = len(roots)
                for core in roots:
                    assert valid(core, 5, f)
                    for g in extensions(core, 6, d, e-f-d, 0):
                        assert valid(g, 6, e) and len(g) == n
                        key = canonical(g)
                        assert key in data
                        seen.add(key)
                hits.update(seen)
                print(n, e, 'cut', q, f, 'cores', len(roots), 'images', len(seen), flush=True)
    assert cases == 15 and hits == data
    assert small == {(14, 20): 1, (15, 25): 1, (15, 26): 7, (15, 27): 101, (16, 31): 0}
    print('rooted cases', cases, 'smaller graphs', sum(small.values()), 'images', len(hits))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
