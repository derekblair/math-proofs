"""Check the nine-price identity edge by edge and the degree choices at 26/77."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from linkedgraph110 import layouts


def contacts():
    total = pairs = extra = 0
    for edges, labels in layouts():
        good = {a for a in range(6) if sum(a in e for e in edges) == 2 and
                all(sum(b in e for e in edges) < 4 or tuple(sorted((a, b))) in edges
                    for b in range(6))}
        for a, b in edges:
            if not {a, b} <= good:
                continue
            pairs += 1
            A, B = ({i for i, lab in enumerate(labels) if m in lab} for m in (a, b))
            U = A | B
            z, = A & B
            C = {i for i, lab in enumerate(labels) if i not in U and len(lab) == 2}
            assert len(U) == 11 and len(C) == 5
            assert set(range(34)) - U == {i for i, lab in enumerate(labels) if not lab & {a, b}}
            assert len({labels[i] for i in C}) == 5
            for i, j in combinations(range(34), 2):
                x, y = labels[i], labels[j]
                if x & y:
                    continue
                total += 1
                # Each distinct row pair meeting {a,b} receives this edge once.
                value = sum(p == a or p == b or q == a or q == b for p in x for q in y)
                u = int(i in U) + int(i == z)
                v = int(j in U) + int(j == z)
                blank = u * (not y) + v * (not x)
                cross = int((i in A and j in B) or (i in B and j in A))
                private = cross * (len(x) == len(y) == 1)
                other = cross * (len(x) == len(y) == 2)
                once = int((i in U and j in C) or (i in C and j in U))
                twice = int((i == z and j in C) or (i in C and j == z))
                assert value + blank + private == u + v + once + twice + other
                extra += twice
    assert pairs > 0 and extra == 5 * pairs
    print('linked good pairs, possible edges, edges needing the shared correction', pairs, total, extra)


def scores():
    strict = []
    equal = []
    for d in range(8):
        lower = max(77-7*d, {4: 51, 5: 44, 6: 37, 7: 30}.get(d, 0))
        for c in range(lower, 78):
            w = 2*c + 2*d*d - 10*d - 94
            if w < 0:
                strict.append((25-d, c))
                continue
            rhs = 5 + w + (w == 0 and d == 6) + 2*(w == 0 and d == 7)
            assert d <= rhs
            if d == rhs and not (d == 7 and w == 0):
                equal.append((d, c, w))
    assert equal == [(5, 47, 0), (6, 41, 0), (7, 34, 2)]
    assert len(strict) == 10
    profiles = [(f, 4, 22-f) for f in range(23) if 5*f + 24 + 7*(22-f) == 154]
    assert profiles == [(12, 4, 10)]
    low = [(f, s, t) for f in range(8) for s in range(5) for t in range(3)
           if f+s+t == 7 and 5*f+6*s+7*t == 42]
    assert low == [(2, 3, 2)]
    print('strict minima by order and edges', sorted(strict))
    print('equality without tied sevens, profiles, low profiles', equal, profiles, low)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run with assertions enabled')
    contacts()
    scores()
