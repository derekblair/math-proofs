"""Apply the tranche-34 floors to the eleven stored 132-edge class witnesses."""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
CASCADE = HERE.parents[2] / 'lean/MathProofs/Erdos151/RamseyFloorCascade.lean'


def floors():
    source = CASCADE.read_text()
    result = {(6, 19): 37, (6, 20): 44, (6, 21): 51}
    for cap, name in ((7, 'seven'), (8, 'eight'), (9, 'nine')):
        table = source.split(f'def {name} : List Line :=', 1)[1].split(']', 1)[0]
        for order, edges in re.findall(r'⟨(\d+),(\d+),\d+,\d+⟩', table):
            result[cap, int(order)] = int(edges)
    assert len(result) == 20
    return result


def main():
    lower = floors()
    tested, passed = set(), set()
    for witness in json.loads((HERE / 'hit_floor.json').read_text())['feasible']:
        sizes = {sum(1 << a for a in label): n for label, n in witness['classes']}
        counts = [(sum(1 << a for a in x), sum(1 << a for a in y), edges)
                  for x, y, edges in witness['counts']]
        key = (sizes.get(0, 0), sum(n for m, n in sizes.items() if m.bit_count() == 1),
               sum(m.bit_count() * n for m, n in sizes.items()))
        assert key not in tested and sum(sizes.values()) == 34 and sum(e for _, _, e in counts) == 132
        tested.add(key)
        failed = 0
        for mask in range(64):
            r = mask.bit_count()
            inside = {m for m in sizes if not m & ~mask}
            n = sum(sizes[m] for m in inside)
            s = sum(m.bit_count() * sizes[m] for m in inside)
            edges = sum(e for x, y, e in counts if x in inside and y in inside)
            # Inside alone, then inside with the r marks restored (§77).
            failed += edges < lower.get((min(8, 3 + r), n), 0)
            failed += edges + s < lower.get((3 + r, n + r), 0)
        if not failed:
            passed.add(key)
        print(key, 'violated floor inequalities:', failed)
    assert len(tested) == 11 and passed == {(3, 23, 39)}


if __name__ == '__main__':
    main()
