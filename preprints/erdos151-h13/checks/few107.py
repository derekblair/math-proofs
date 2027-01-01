"""Scalar regressions for the outside count and last witness charge."""
from ast import literal_eval
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path


def check():
    source = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151/RamseyEdges.lean'
    data = source.read_text().split('def coefficients',1)[1]
    table = literal_eval(data.split('| 8 =>',1)[1].split('| 9 =>',1)[0].strip())
    assert len(table) == 38 and all(n <= 8 + table[n][0] for n in range(37))
    print('linear edge bounds', len(table)-1)

    # All internal graphs on three named sixes. Any common or repeated
    # outside contacts only increase the lower bound on the far set.
    assert 8*34-2*131-3*(8-6) == 4
    cases = Counter()
    for bits in product(range(2), repeat=3):
        e = sum(bits)
        if e == 3:
            continue
        for n in range(1,5):
            for losses in combinations_with_replacement(range(1,5),n):
                if sum(losses) != 4:
                    continue
                size = 34-3-(3*6-2*e)
                lower = 2*size-sum(losses)
                upper = sum((8-3+e)*q for q in losses)
                assert lower-upper == 2
                cases[e,lower,upper] += 1
    assert sum(cases.values()) == 35
    print('internal edges, lower, upper and multiplicity', sorted(cases.items()))

    # Count every high neighbor of a fixed six only once. Its other
    # low neighbors have loss one or two, with at most seven places.
    costs = []
    for count in range(8):
        for q in product((1,2),repeat=count):
            load = 2+sum(q)
            assert load-2 >= count
            costs.append(load-2)
    assert len(costs) == 255
    print('witness loss vectors', len(costs))
    tests = 0
    for label, edges in product((1,2),product(range(2),repeat=3)):
        if all(edges):
            continue
        d,k = edges[0],sum(edges[1:])
        for load in range(1,2*(8-label)+1):
            payment = 20-2*d-k + 8-label+load-k
            assert payment-(12+6-label) >= 6+load
            tests += 1
    print('nonblank spare inequalities', tests)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    check()
