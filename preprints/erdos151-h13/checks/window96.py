"""Check the two lists against the outer seed generator and branch ledgers."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from branch96 import BRANCHES
from cut65 import FAMILY
from seeds95 import JOBS, branches


def check():
    lean = (FAMILY/'RamseyWindow96.lean').read_text()

    def read(name):
        line = lean.split('def '+name+' : List (ℕ × ℕ) := ', 1)[1].splitlines()[0]
        rows = [(24-int(d), int(c)) for d, c in re.findall(r'\((\d+),(\d+)\)', line)]
        assert len(rows) == len(set(rows)) == 6
        return set(rows)

    early, late = read('early'), read('late')
    assert early == set(BRANCHES) | {(17, 25), (17, 26)}
    assert early.isdisjoint(late)
    assert (early | late) == set(branches(*JOBS[-1])) - {(17, 24)}
    scores = []
    for q, c in late:
        d = 24-q
        scores.append(2*c+2*d*d-10*d)
    assert sorted(scores) == [76, 76, 78, 78, 80, 80]
    deficit = 25*82-(25-10)*136
    assert deficit == 10
    for b, required in [(76, 2), (78, 3), (80, 5)]:
        for d in range(8):
            for c in range(69):
                score = 2*c+2*d*d-10*d
                if score >= b:
                    assert score+(82-b)*(score <= 80) >= 82
        assert (required-1)*(82-b) < deficit <= required*(82-b)
    print('early', sorted(early))
    print('late', sorted(late))
    print('scores', sorted(scores), 'low vertex bounds', 2, 3, 5)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    check()
