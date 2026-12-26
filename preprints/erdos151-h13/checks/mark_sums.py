"""Sum the fifteen four-mark tests. All edge counts here are unordered."""
from itertools import combinations
from math import comb
from pathlib import Path
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from count_triples import triples
from seven_extensions import LINES


def copies(i):
    return comb(6-i, 2)


def charge(i):
    return i*(9-i)//2


def check_coefficients():
    # Read the existing cap-seven floors up to order 24, then use the
    # second deletion search. A graph at or above 29 is impossible.
    source = (HERE.parents[2]/'lean/MathProofs/Erdos151/RamseyEdges.lean').read_text()
    row = source.split('def coefficients', 1)[1].split('| 7 =>', 1)[1].split(']', 1)[0]
    lower = [int(x) for x in re.findall(r'\((\d+),', row)][:25]
    for n, e, _ in LINES:
        assert n == len(lower)
        lower.append(e+1)
    assert len(lower) == 30 and 2*lower[29] > 29*7
    assert all(10*n-187 <= lower[n] for n in range(29))
    # Count actual mark choices for each possible label and disjoint pair.
    choices = [sum(1 << i for i in group) for group in combinations(range(6), 4)]
    occurrences = [sum(not (x & ~k) for k in choices) for x in range(64)]
    for x in range(64):
        i = x.bit_count()
        assert occurrences[x] == copies(i)
        for y in range(64):
            if x & y:
                continue
            j = y.bit_count()
            assert occurrences[x | y] + charge(i) + charge(j) == 14 + (i-1)*(j-1)
        for r in (7, 10):
            if r == 7 and i > 2:
                continue
            for d in range(min(8, 9-i)+1):
                slack = 9-i-(i == 0)-d
                assert (10-i)*occurrences[x] + d*charge(i) + r*slack >= (
                    141 - 22*i + 9*(i == 0) + 3*(i == 1))


def margin(edges, t, p, s):
    # Four times the upper bound minus four times the lower bound.
    r = 7 if s+2*t+p == 68 else 10
    slack = 306-2*edges-s-t
    assert min(slack, s+2*t+p-68, s+t-34) >= 0
    return 4*(14*edges - 2589 + 22*s - 9*t - 3*p + r*slack) + t*t + (s+t-34)**2


def controls():
    # Test just the restored four-mark graphs of the eleven stored
    # examples. These edge totals need not be realizable by any graph.
    floors = {n: e+1 for n, e, _ in LINES}
    seen = set()
    for witness in json.loads((HERE/'hit_floor.json').read_text())['feasible']:
        classes = witness['classes']
        key = tuple(sum(n for label, n in classes if len(label) == i) for i in (0, 1))
        key += (sum(len(label)*n for label, n in classes),)
        assert key not in seen
        seen.add(key)
        bad = 0
        for marks in combinations(range(6), 4):
            kept = [(label, n) for label, n in classes if set(label).issubset(marks)]
            order = 4 + sum(n for _, n in kept)
            edges = sum(len(label)*n for label, n in kept)
            edges += sum(e for a, b, e in witness['counts'] if set(a+b).issubset(marks))
            bad += order >= 29 or edges < floors.get(order, 0)
        assert bad > 0
        print('stored', key, 'failed four-mark tests', bad)
    assert len(seen) == 11


def main():
    check_coefficients()
    controls()
    for e, expected in ((125, 11), (126, 11), (127, 13), (128, 16), (129, 17),
                        (130, 21), (131, 17), (132, 5)):
        before = triples(e)
        rejected = {k: margin(e, *k) for k in before if margin(e, *k) < 0}
        assert len(rejected) == expected
        print(e, 'before', len(before), 'excluded', len(rejected), 'left', len(before)-len(rejected))
        if e == 131:
            assert {(8, 16, 36), (8, 17, 36), (7, 19, 36), (7, 19, 37)} <= rejected.keys()
        if e == 132:
            assert (6, 20, 36) in rejected
        if e >= 131:
            source = (HERE.parents[2]/'lean/MathProofs/Erdos151/RamseyMarkSums.lean').read_text()
            block = source.split(f'def rejected{e} :', 1)[1].split(']', 1)[0]
            listed = [tuple(map(int, m)) for m in re.findall(r'\((\d+),(\d+),(\d+)\)', block)]
            assert len(listed) == len(rejected) and set(listed) == rejected.keys()
            print('negative margins', rejected)


if __name__ == '__main__':
    main()
