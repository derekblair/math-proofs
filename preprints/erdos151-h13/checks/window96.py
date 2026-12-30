"""Check the two lists against the outer seed generator and branch ledgers."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from branch96 import BRANCHES, SCORE76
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
    # The split with the two score-76 minima retains all earlier cases,
    # including ties at larger scores on 17 and 20 vertices.
    high = (FAMILY/'RamseyHigh96.lean').read_text()

    def new_list(name):
        raw = high.split('def '+name+' : List (ℕ × ℕ) :=', 1)[1].split(']', 1)[0]
        pairs = [(24-int(d), int(c)) for d, c in re.findall(r'\((\d+),(\d+)\)', raw)]
        assert len(pairs) == len(set(pairs))
        return set(pairs)

    first, last = new_list('through76'), new_list('above76')
    assert set(SCORE76) == {(18, 32), (19, 38)}
    assert first == early | set(SCORE76)
    assert last == late - first == {(18, 33), (18, 34), (19, 39), (19, 40)}
    for d in range(8):
        for c in range(69):
            z = 2*c+2*d*d-10*d
            assert (z >= 78) == (68-c+5*d <= 29+d*d)
            if z >= 78:
                assert z+4*(z == 78)+2*(z == 80) == 82+max(0, z-82)
    print('above 76 after earlier branches', sorted(last))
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
