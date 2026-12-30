"""Read the two Lean interval chains independently of the cost model.

Check the original interface, coverage from zero to the unbounded endpoint,
the charging modes used downstream, and the exact inputs of each guard.
This source audit does not replace kernel evaluation of the intervals.
"""
from collections import defaultdict
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut_families import FAMILY

# Each entry gives total order, degree, budget. The four exceptions are
# the full-row checks used in the subsequent 83-edge calculation.
PLAN = {(19, 38): (417, [(25, 5, 21)]),
        (20, 45): (479, [(25, 4, 15), (27, 6, 31), (28, 7, 40)])}
FULL = {99, 212, 220, 221}
GUARD = {272: 63, 274: 63, 290: 783, 315: 2079, 323: 1055, 328: 2079, 330: 1055, 447: 63}


def audit(folder, q, c):
    name = f'RamseyBlock{q}E{c}'
    parts = sorted(folder.glob(name+'Part*.lean'))
    assert parts
    proof = (folder/(name+'.lean')).read_text()
    assert proof.startswith(f'import MathProofs.Erdos151.{parts[-1].stem}\n')
    intervals = defaultdict(list)
    guards = {}
    for i, part in enumerate(parts):
        assert part.stem == name+f'Part{i:03}'
        text = part.read_text()
        if i:
            assert text.startswith(f'import MathProofs.Erdos151.{parts[i-1].stem}\n')
        assert 'set_option Elab.async false' in text
        assert 1 <= text.count('by decide +kernel') - text.count('theorem guard_') <= 64
        for label, mask, row in re.findall(r'theorem guard_(\w+) : extraCheckFor 5 5 (\w+) (\d+) = true', text):
            assert label not in guards
            guards[label] = (mask, int(row))
        for check, j, expr, lo, hi in re.findall(
                r'theorem (empty\w+)_(\d+) : (.+) (\d+) (\d+) = \[\] := by decide \+kernel', text):
            assert len(intervals[check]) == int(j)
            intervals[check].append((expr, int(lo), int(hi)))
    graphs, jobs = PLAN[q, c]
    checks = set()
    used = decisions = reused = 0
    for n, d, t in jobs:
        prefix = f'{n}_{q}_{c}'
        assert f'theorem block{prefix} : Blocked family{q}_{c} 6 {d} {t} :=' in proof
        for i in range(graphs):
            label, mask = f'empty{prefix}_{i}', f'mask{q}_{c}_{i}'
            checks.add(label)
            grow = n == 28 or (n == 27 and i not in FULL)
            mode = str(grow).lower()
            claim = f'theorem {label} : survivors {mask} 6 {d} {t} {mode} = [] :=\n'
            assert proof.count(claim) == 1
            body = proof.split(claim)[1].split('\n\n', 1)[0]
            if n == 28 and i not in FULL:
                assert body.strip() == f'grow_succ empty27_20_45_{i}'
                reused += 1
                continue
            entries = intervals.pop(label)
            assert entries and body.startswith('  Between.empty')
            assert body.count('Between.join') == len(entries)-1
            if n == 27 and i in GUARD:
                assert guards.pop(label) == (mask, GUARD[i])
                used += 1
                expr = f'guardedSix {mask} {GUARD[i]} {t}'
                lemma = f'empty_guarded_six guard_{label}'
            else:
                expr = f'budgetChunk {mask} 6 {d-1} {t} {mode}'
                lemma = 'empty_budget_chunk'
            left = 0
            for j, (test, lo, hi) in enumerate(entries):
                assert test == expr and lo == left
                assert (hi == 0) == (j+1 == len(entries)) and (hi == 0 or lo < hi)
                assert body.count(f'({lemma} {label}_{j})') == 1
                left = hi
                decisions += 1
    assert not intervals and not guards
    assert checks == set(re.findall(r'theorem (empty\w+) : survivors', proof))
    assert checks == set(re.findall(r'Blocked.cons (empty\w+) ', proof))
    print(name, 'parts', len(parts), 'claims', len(checks), 'intervals', decisions,
          'guards', used, 'reused', reused)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    for pair in PLAN:
        audit(FAMILY, *pair)
