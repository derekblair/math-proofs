"""Check the numerical inequalities for selecting a different minimum.

If every adjusted score is at least 94 and only sevens attain 94, put
s = (adjusted score - 94)/2. Sum s = 10. Every vertex with s = 0
touches a degree outside {4,7}. These degrees can supply at most ten
incidences, while at least sixteen are needed.
"""
from itertools import combinations_with_replacement
import sys


def main():
    assert 16*154 == 26*94 + 2*10
    assert 5*(154 + 3*10 - 7*26) == 10 < 26-10
    tied = []
    cases = 0
    for d in range(8):
        for c in range(77-7*d, 78):
            s = c + d*d - 5*d - 47
            if s < 0:
                continue
            if not s and d != 7:
                tied.append((25-d, c))
                continue
            assert d*(d not in (4, 7)) <= 5*(d + 3*s - 7)
            cases += 1
    assert tied == [(21, 51), (20, 47), (19, 41)]
    hits = []
    for neighbors in combinations_with_replacement(range(8), 7):
        if sum(neighbors) == 77-33:
            hits.append(sum(x not in (4, 7) for x in neighbors))
    assert min(hits) == 1
    print('rate cases, neighbor multisets, minimum hits', cases, len(hits), min(hits))
    print('replacement ties at 94', tied)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB tie111.py')
    main()
