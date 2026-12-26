"""Cross-check the outside count, both deletion steps and the new layer filters."""
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from budget_rows import FAMILY
from count_triples import triples
from mark_sums import margin

EDGES = (FAMILY/'RamseyEdges.lean').read_text()
CUTOFF = list(map(int, EDGES.split('def cutoff', 1)[1].split('[', 1)[1].split(']', 1)[0].split(',')))


def coefficients(k):
    row = EDGES.split('def coefficients', 1)[1].split(f'| {k} =>', 1)[1].split(']', 1)[0]
    return [int(c) for c in re.findall(r'\((\d+),', row)]


def outside():
    # d neighbors in the ten-set need at least 25-R contacts outside.
    bounds = [min(7*d, d*(10-d), 7*d+CUTOFF[8-d]-25) for d in range(8)]
    assert all(b+7*d <= d*d+29 for d, b in enumerate(bounds))
    counts = [ds for ds in combinations_with_replacement(range(8), 10) if sum(ds) % 2 == 0]
    best = max(sum(ds)//2 for ds in counts if sum(d*d for d in ds) <= sum(bounds[d] for d in ds))
    assert best == 20 < 2589+9*6+3*18-14*131-22*38-6
    print('outside bounds', bounds, 'even degree multisets', len(counts), 'edge limit', best)


def cascade():
    six = coefficients(6)
    six[19:22] = [37, 44, 51]
    assert (26-10)*146 < 26*90
    forced = [(d, c) for d in range(8) if 25-d < CUTOFF[6] for c in range(six[25-d], 74)
              if 2*c+2*d*d < 10*d+90]
    assert forced == [(5, 44), (6, 37), (6, 38), (7, 30)]
    print('forced degree and size at 26', forced)
    seven = coefficients(7)
    seven[22:30] = [42, 49, 56, 65, 73, 83, 93, 102]
    eight = coefficients(8)
    src = (FAMILY/'RamseyDeepFloors.lean').read_text()
    entries = [tuple(map(int, z)) for z in re.findall(r'⟨(\d+),(\d+),(\d+),(\d+)⟩', src)]
    assert [n for n, *_ in entries] == list(range(27, 43))
    for n, e, a, b in entries:
        k, prev = (8, seven) if n < 36 else (9, eight)
        assert 0 <= a <= n and 2*(e-1)*(n-a) < n*b
        for d in range(k+1):
            q = n-d-1
            if q >= CUTOFF[k-1]:
                continue
            raised = k == 8 and n >= 32 and q == 26
            assert not raised or d >= 5
            c = prev[q] + raised
            assert 2*c+2*d*d >= a*d+b, (n, e, a, b, d, q, c)
        if k == 8:
            eight[n] = e
    print('floors at 27 to 35 and 36 to 42', eight[27:36], [e for n, e, *_ in entries if n >= 36])
    assert eight[34] == 126 and entries[-2][1] == 169
    assert seven[26] < 9*26-160
    seven[26] += 1
    assert all(seven[n] >= 9*n-160 for n in range(29))
    patterns = [rows for rows in product(range(6, 9), repeat=6) if sum(rows) <= 39]
    for rows in patterns:
        for a, b in combinations(rows, 2):
            assert 41-2-min(a, b) >= 32
    assert 41-2-min(8, 8) < 32
    print('ordered row patterns', len(patterns), 'deletion pairs', 15*len(patterns))


def charges():
    # Derive the vertex allowance from the actual number of four-mark
    # supersets, for each degree, label size and allowed missing-degree rate.
    choices = list(combinations(range(6), 4))
    count = 0
    for i in range(7):
        copies = sum(set(range(i)) <= set(u) for u in choices)
        assert copies == comb(6-i, 2)
        for d in range(min(8, 9-i)+1):
            for r, maximum in [(7, 2), (9, 3), (10, 6)]:
                if i > maximum:
                    continue
                slack = 9-i-(i == 0)-d
                assert (9-i)*copies + d*(i*(9-i)//2) + r*slack >= (
                    129-19*i+6*(i == 0)+2*(i == 1))
                count += 1
            if d >= 5:
                assert (9-i)*copies + d*(i*(9-i)//2-7) >= 70+9*(i == 0)-14*i
    assert 34*70-15*(160-4*9) == 520
    gaps = [(4*(520+9*t)-56*s-min(t*t, 4*t)-max(0, s+t-34)**2, t, s)
            for t in range(3, 9) for s in range(39)]
    assert min(gaps) == (2, 3, 38)
    print('uniform bound cases', len(gaps), 'minimum shortfall, blanks, incidences', min(gaps))
    assert 34*129-15*(160-4*9) == 2526
    # With five blanks, 24 private vertices and 39 incidences,
    # the other five labels have size at least three by Section 44.
    assert [ds for ds in combinations_with_replacement(range(3, 7), 5)
            if sum(ds) == 39-24] == [(3,)*5]
    labels = list(combinations(range(6), 3))
    assert all(sum(set(a).isdisjoint(b) for b in labels) == 1 for a in labels)
    # Ten complement pairs, two copies at most per label. The largest
    # weighted edge sum is smaller than the 24 required by the inequality.
    best = {0: 0}
    for _ in range(10):
        nxt = {}
        for total, h in best.items():
            for u, v in product(range(3), repeat=2):
                key = total+u+v
                if key <= 5:
                    nxt[key] = max(nxt.get(key, 0), h+4*u*v)
        best = nxt
    assert best[5] == 16 <= 20 < 2526+6*5+2*24-14*131-19*39-5
    print('vertex cases', count, 'five triples maximum weighted edges', best[5])


def nine(e, t, p, s):
    if s > 39:
        return True
    r = {68: 7, 69: 9}.get(s+2*t+p, 10)
    slack = 306-2*e-t-s
    return (4*(14*e+19*s+r*slack-2526-6*t-2*p)
            + min(t*t, 4*t) + (s+t-34)**2) >= 0


def layers():
    src = (FAMILY/'RamseyEndpointLists.lean').read_text()
    final = (FAMILY/'RamseyDeepTests.lean').read_text()
    def read(body, tag):
        items = body.split('def '+tag+' ', 1)[1].split(']', 1)[0]
        return [tuple(map(int, z)) for z in re.findall(r'\((\d+),\s*(\d+),\s*(\d+)\)', items)]
    for e in range(126, 133):
        old = [z for z in triples(e) if margin(e, *z) >= 0]
        contacted = [(t, p, s) for t, p, s in old
                     if margin(e, t, p, s)+4*t-t*t >= 0 and s >= 39]
        kept = [z for z in contacted if nine(e, *z)]
        if e >= 131:
            known = read(src, f'at{e}')
            assert len(known) == (42 if e == 131 else 7)
            assert set(kept) == {z for z in known if z[2] >= 39}
            kept = [z for z in kept if z != (5, 24, 39)]
            # Check table131 and table132 separately, without invoking long39.
            # The first starts on belowSix and also uses no_full39.
            if e == 131:
                base = [z for z in known if z[0] < 6]
                assert len(base) == 41
                table = [z for z in base if nine(e, *z) and z != (5, 24, 39)]
                assert table == [z for z in base if z[2] >= 39 and z != (5, 24, 39)]
                assert [sum(z[0] == i for z in table) for i in range(6)] == [1, 3, 6, 9, 9, 5]
            else:
                table = [z for z in known if nine(e, *z)]
                assert table == read(final, 'deep132')
            assert len(kept) == len(set(table)) == (33 if e == 131 else 3)
            assert set(kept) == set(table)
        print(e, 'old margin', len(old), 'contacts and 39 incidences', len(contacted),
              'left', len(kept), 'minimum incidences', min(s for t, p, s in kept))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    outside()
    cascade()
    charges()
    layers()
