"""Replay the smaller rooted classification with the original core generator.

The generator retains the 31-edge lower bound. Use 32 only when selecting
cuts, after independently testing that the smaller family is empty.
"""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from floor_extensions import FLOORS, canonical, extensions, graphs, valid, vertices
from row_cuts import LINES, read_masks

FAMILY = HERE.parents[2]/'lean/MathProofs/Erdos151'
MINIMUM = FLOORS[5][:16] + (32, 38)
UPDATED = {**LINES, (21, 51): (8, 64)}
LIMIT = {3: 14, 4: 19, 5: 25, 6: 31}


def line_cases():
    source = (FAMILY/'RamseyRowCuts.lean').read_text()
    lines = re.findall(r'exact ⟨(\d+),(\d+),by decide,by decide \+kernel⟩', source)
    assert [tuple(map(int, line)) for line in lines] == list(UPDATED.values())
    assert not graphs(5, 16, 31)
    cases = []
    for (n, e), (a, b) in UPDATED.items():
        assert (n-a)*2*e < n*b
        for d in range(7):
            q = n-1-d
            if q >= 18:
                continue
            stop = max(MINIMUM[q], (a*d+b+1)//2-d*d)
            for c in range(MINIMUM[q], stop):
                cases.append((n, e, q, c))
    assert len(cases) == 13
    assert set(cases) == {(19, 36, 14, 20), (20, 43, 14, 20), (20, 43, 15, 25),
                          (20, 44, 14, 20), (20, 44, 15, 25), (20, 44, 15, 26),
                          (21, 50, 15, 25), (21, 51, 15, 25), (21, 51, 15, 26),
                          (21, 52, 14, 20), (21, 52, 15, 25), (21, 52, 15, 26),
                          (21, 52, 15, 27)}
    return cases


def exceptions():
    # No other cut implies these four upper bounds on the neighbor sum.
    assert {d: 52 - max(MINIMUM[20-d], {14: 21, 15: 27, 16: 33}.get(20-d, 0))
            for d in range(3, 7)} == LIMIT
    penalties = {d: 50+2*d*d-10*d-2*r for d, r in LIMIT.items()}
    assert penalties == {3: 10, 4: 4, 5: 0, 6: 0}
    possible = []
    for ds in combinations_with_replacement(range(3, 7), 21):
        if sum(ds) != 104 or sum(d*d-LIMIT[d] for d in ds) > 0:
            continue
        # Even the d smallest other degrees must fit at every root.
        if all(sum((ds[:i]+ds[i+1:])[:d]) <= LIMIT[d] for i, d in enumerate(ds)):
            possible.append(ds)
    assert possible == [(4, 4) + (5,)*18 + (6,)]
    for d, others in [(4, (4,)+(5,)*18+(6,)), (5, (4,4)+(5,)*17+(6,))]:
        for ns in combinations_with_replacement(range(4, 7), d):
            if sum(ns) > LIMIT[d] or not Counter(ns) <= Counter(others):
                continue
            if d == 4:
                assert ns == (4, 5, 5, 5)
            elif 6 in ns:
                assert 4 in ns
    assert 2*4-6 == 2 and 52-6*5 == 22
    print('exceptional degree counts', sorted(Counter(possible[0]).items()))


def isolated(g):
    return any(m.bit_count() == 1 and g[m.bit_length()-1] == 1 << x for x, m in enumerate(g))


def main():
    cases = line_cases()
    exceptions()
    cases.remove((21, 52, 15, 27))
    cases.append((21, 52, 16, 32))
    source = (FAMILY/'RamseyFocusedRows.lean').read_text()
    block = source.split('def ordinaryCuts', 1)[1].split(']', 1)[0]
    listed = [tuple(map(int, row)) for row in
              re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)', block)]
    assert sorted(cases) == listed and len(set(listed)) == 13
    cases.append((21, 52, 14, 22))
    data = read_masks()
    hits = set()
    smaller = {}
    for n, e, q, c in cases:
        special = (q, c) == (14, 22)
        cores = [g for g in graphs(5, q, c) if not special or isolated(g)]
        if special:
            # Independent way to generate the isolated-edge family.
            assert {canonical((2, 1)+tuple(m << 2 for m in g)) for g in graphs(4, 12, 21)} == set(cores)
        smaller[q, c] = len(cores)
        seen = set()
        tried = 0
        for core in cores:
            assert valid(core, 5, c)
            d = n-1-q
            for g in extensions(core, 6, d, e-c-d, 0):
                assert len(g) == n and valid(g, 6, e)
                tried += 1
                if special and sum(m.bit_count() == 6 for m in g) != 1:
                    continue
                key = canonical(g)
                assert key in data
                seen.add(key)
        if special:
            assert tried == 140 and not seen
        print(n, e, 'cut', q, c, 'cores', len(cores), 'completions', tried, 'images', len(seen))
        hits.update(seen)
    assert hits == data and len(cases) == 14
    assert smaller == {(14, 20): 1, (15, 25): 1, (15, 26): 7, (16, 32): 5, (14, 22): 2}
    # Read the actual cuts back from every input, without using the
    # canonicalizer. Even the ordinary cases reach the whole catalogue.
    for g in data:
        deg = [v.bit_count() for v in g]
        e = sum(deg)//2
        assert any((len(g), e, len(g)-1-deg[v], e-sum(deg[y] for y in vertices(m)))
                   in cases[:-1] for v, m in enumerate(g))
    print('ordinary cases', len(cases)-1, 'special 1, smaller graphs', sum(smaller.values()),
          'catalogue', len(hits))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
