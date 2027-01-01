"""Print a conditional Lean check of every join in the alternate chains.

Pass the scratch directory produced by chain97.py. Each proof takes the
individual results it uses as parameters, preserving their precise types.
This does not run or certify the computations in the parameters.
"""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from chain97 import NS


def generate(folder):
    print('import MathProofs.Erdos151.RamseyPackNineteen')
    print('import MathProofs.Erdos151.RamseyPackTwenty')
    print('import MathProofs.Erdos151.RamseyWeighted97\n')
    print('namespace ' + NS + '.Joins')
    print('set_option maxRecDepth 65536\nset_option maxHeartbeats 8000000\n')
    for q, c in [(19, 38), (20, 45)]:
        stem = f'RamseyWeight97Q{q}E{c}'
        paths = sorted(folder.glob(stem + 'Part*.lean')) + [folder / (stem + '.lean')]
        facts = {}
        joins = []
        for path in paths:
            for decl in path.read_text().split('\n\n'):
                if not decl.startswith('theorem '):
                    continue
                head, term = decl.split(' :=', 1)
                name, statement = head[8:].split(' : ', 1)
                if name.startswith(('low_', 'valid_')):
                    continue
                assert name not in facts
                facts[name] = statement
                if term.startswith((' by decide', '\n  Weight97.empty')):
                    continue
                uses = re.findall(r'\b(?:empty|part)\w+', term)
                uses = [u for u in uses if u != 'empty_budget_chunk']
                assert uses and all(u in facts for u in uses)
                # Fresh local names keep the parameters distinct from prior theorems.
                print('theorem check_' + name)
                for u in uses:
                    print(f'    ({u} : {facts[u]})')
                print(f'    : {statement} :={term}\n')
                joins.append(name)
        assert len(joins) == (28 if q == 19 else 48)
        for name in joins:
            if name.startswith('block'):
                print('#print axioms check_' + name)
    print('end ' + NS + '.Joins')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit(__doc__)
    generate(Path(sys.argv[1]))
