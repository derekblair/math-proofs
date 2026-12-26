"""Replay the inclusive degree and edge ranges in every call to checkCuts."""
from ast import literal_eval
from collections import Counter
from pathlib import Path
import re

FAMILY = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151'
EDGES = (FAMILY/'RamseyEdges.lean').read_text()
LIMITS = literal_eval(re.search(r'def cutoff .*? := (\[.*?\])', EDGES)[1])
FLOORS = {int(k): [x for x, _, _ in literal_eval(entries)]
          for k, entries in re.findall(r'\| (\d+) => (\[.*?\])', EDGES, re.S)}
SIX = (FAMILY/'RamseyFloorCascade.lean').read_text().split('def six ', 1)[1].split('def seven', 1)[0]
IMPROVED = {int(q): int(c) for q, c in re.findall(r'if n = (\d+) then (\d+)', SIX)}


def tables():
    # Use the conclusion of the theorem for the order and the edge count.
    for path in sorted(FAMILY.glob('Ramsey*.lean')):
        if not path.stem.startswith(('RamseyCut', 'RamseyPack', 'RamseyBudgetFloor',
                                     'RamseyActiveInputs', 'RamseyEarlierFloors')):
            continue
        src = path.read_text()
        pattern = (r'Known V (\d+) (\d+) (\d+) \w+ := by\s+'
                   r'refine assemble \(k := (\d+)\) (\d+) (\d+) (\[.*?\])')
        jobs = re.findall(pattern, src)
        assert len(jobs) == src.count('refine assemble '), path
        for cap, n, e, k, a, b, cuts in jobs:
            assert int(k)+1 == int(cap)
            kind = 'small' if path.stem == 'RamseyCutSmall' else 'other'
            yield kind, int(k), int(n), int(e), int(a), int(b), literal_eval(cuts)
        pattern = (r'Floor V 7 (\d+) (\d+) := by\s+'
                   r'refine from_cuts \(n := (\d+)\) \(e := (\d+)\) (\d+) (\d+) (\[.*?\])')
        jobs = re.findall(pattern, src)
        assert len(jobs) == src.count('refine from_cuts '), path
        for size, goal, n, e, a, b, cuts in jobs:
            assert size == n and int(e)+1 == int(goal)
            yield 'budget', 6, int(n), int(e), int(a), int(b), literal_eval(cuts)


def check():
    assert IMPROVED == {19: 37, 20: 44, 21: 51}
    totals, cells, branches = Counter(), Counter(), Counter()
    for kind, k, n, e, a, b, cuts in tables():
        assert k <= 9 and (n-a)*2*e < n*b and 0 <= a <= n
        needed = set()
        for d in range(k+2):
            q = max(0, n-d-1)
            for c in range(e+1):
                cells[kind] += 1
                if q >= LIMITS[k]:
                    continue
                floor = FLOORS[k][q]
                if kind == 'budget':
                    floor = IMPROVED.get(q, floor)
                if floor <= c and 2*c <= q*k and 2*(c+d*d) < a*d+b:
                    needed.add((d, c))
        assert needed <= set(cuts), (n, e, needed-set(cuts))
        assert len(set(cuts)) == len(cuts)
        totals[kind] += 1
        branches[kind] += len(needed)
    print('kind, tables, cells, required pairs')
    for kind in sorted(totals):
        print(kind, totals[kind], cells[kind], branches[kind])
    assert totals == {'small': 8, 'other': 21, 'budget': 7}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    check()
