"""Check the joint deletion, restoration and positive walk inequalities."""
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from deficit import graphs, previous


def local():
    floors = {25: 65, 26: 74, 27: 83, 28: 93}
    seen = 0
    for d in range(5, 9):
        c = floors[33-d]+d*d-6*d-81
        assert c == (7, 2, 0, 0)[d-5]
        for i in range(10-d):
            blank, single, positive = i == 0, i == 1, i >= 2
            h, excess = 9-d-i-blank, max(i-2, 0)
            q = d-5 if positive else 0
            b = 3*(i == 4) + (i == 3 and d == 6)
            # Directly subtract the slope-nine line.
            a = (9-i)*comb(6-i, 2)+d*(i*(9-i)//2-7)-70-9*blank+14*i
            assert a == h*(7*blank+3*single)+2*b
            assert 2*a+3*c >= 6*h+10*excess
            assert 24+3*q+2*b <= a+3*d+9*positive
            assert 7*positive <= c+5*q
            assert 4*positive+3*excess <= c+2*q+3*b
            seen += 1
    for d in range(5, 8):
        for n in range(d+1):
            gap = n*n+2*n*(d-5)+20-9*n-7*(d-5)
            assert gap >= 0 and (d == 7 or gap >= 7*(n-5))
    print('vertex cases', seen, 'deletion budget', 22*126-2754)


def walks():
    # Put the extra unit of weight at each possible vertex in turn.
    checked = 0
    for u in (4, 5):
        for rows in graphs(u):
            pairs = [(i, j, (rows[i] & rows[j]).bit_count()) for i, j in combinations(range(u), 2)]
            for q in product(range(3), repeat=u):
                if any(k > q[i]+q[j] for i, j, k in pairs):
                    continue
                for a in range(u):
                    if q[a] > 1:
                        continue
                    w = 2*sum((1+(i == a))*(1+(j == a)) for i, j, _ in pairs if rows[i] >> j & 1)
                    assert 8*w+9*sum(q) <= 20*u+2*u*sum(q)+89
                    checked += 1
    print('single-triple walk checks', checked)


def arithmetic():
    for t in range(3, 7):
        u = t+4
        cap = (5+t)**2//2
        # For two or more excess marks, even the contact bound suffices.
        assert 10*t+20-16 > cap
        # With one triple, try the entire relaxed degree budget. The
        # smallest admissible gain is the easiest case for this test.
        margins = []
        for q, b in product(range(2*u+1), range(2)):
            if 7*u > 18+5*q or 4*u+3 > 18+2*q+3*b:
                continue
            gain = max(0, 23-3*t, 60+3*q+2*b-9*u)
            need = 18*t+2*gain-52-min(2*t, t*t//2)
            upper = min(cap, (20*u+(2*u-9)*q+89)//8)
            margins.append(need-upper)
        assert min(margins) == (2, 2, 1, 3)[t-3]
        print('blanks', t, 'degree budgets', len(margins), 'minimum shortfall', min(margins))


def census():
    counts = []
    for e in range(126, 131):
        before = []
        for t, p, s in previous(e):
            excess = s+2*t+p-68
            q = max(0, s+3*t+2*p-102)
            if (133-e)*q > 272-2*e-2*excess+q:
                continue
            if 2*excess+(3+2*max(0, 128-e))*q > 22*e-2754:
                continue
            if t == 5 and (p > 23 or (s == 39 and p > 22)) or (t == 6 and s == 39 and p > 19):
                continue
            before.append((t, p, s))
        after = [(t, p, s) for t, p, s in before if e != 126 or s != 39 or 2*t+p == 29]
        if e == 126:
            assert sum(s == 39 for _, _, s in before) == 13
            kept = [(t, p) for t, p, s in after if s == 39]
            assert kept == [(3, 23), (4, 21), (5, 19), (6, 17)]
            print('126 edges, 39 incidences, remaining pairs', kept)
        counts.append(len(after))
    assert counts == [495, 434, 332, 210, 99] and sum(counts) == 1570
    print('remaining by edge count', counts, 'total', sum(counts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    local()
    walks()
    arithmetic()
    census()
