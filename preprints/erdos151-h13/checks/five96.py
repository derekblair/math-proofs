"""Replay the 22-vertex obstruction and the three profile differences."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut65 import FAMILY
from missed_leaves import layouts
from price95 import current


def leaf():
    # Generate the degree-four cases again, without the Lean data.
    cases = list(layouts())
    data = (FAMILY/'RamseyLeafRowsData.lean').read_text()
    masks = [tuple(map(int, raw.split(','))) for raw in
             re.findall(r'def leaf6[34][a-d] : List ℕ :=\s*\[([\d,\s]+)\]', data)]
    assert len(cases) == len(masks) == 6
    assert {tuple(g) for _, g in cases} == set(masks)
    sizes = sorted(sum(v.bit_count() for v in g)//2 for g in masks)
    assert sizes == [63, 63, 64, 64, 64, 64]
    print('edges in degree-four cases', sizes)
    return min(sizes)


def pair(floor):
    assert [(a, c) for a, c in product(range(35), repeat=2)
            if 3*a+2*5+c == 8*34-260] == [(0, 2)]
    sixes = range(5)
    edges = list(combinations(sixes, 2))
    # At least 34-30 vertices see both sevens. The cap-six cutoff
    # forces equality and exhausts the remaining thirty contacts.
    common = 34-6*5
    assert common == 22-34+2*8 == 4
    shapes = Counter()
    for mask in range(1 << len(edges)):
        deg = [0]*5
        for i, (u, v) in enumerate(edges):
            if mask >> i & 1:
                deg[u] += 1
                deg[v] += 1
        if max(deg) > 1:
            continue
        # The one six seen by each seven. Exactly the isolated
        # sixes must be common neighbors.
        for y, z in product(sixes, repeat=2):
            if all(deg[v]+(v == y == z) == 1 for v in sixes):
                shapes[mask.bit_count(), y == z] += 1
    assert shapes == {(2, True): 15}
    first = 130-(6+6*8)
    exclusive = 7-common
    results = [first-8*exclusive+cross for cross in range(exclusive**2+1)]
    assert first == 76 and max(results) == 61 < floor
    # The shared six sends four edges into H. Every other six
    # belongs to H and sends at least five. No vertex takes two.
    assert 6-2 + 4*5 > 22
    print('matchings with shared six, first cut, second cut range', sum(shapes.values()),
          first, min(results), max(results))


def profiles():
    before = {(t, p, s) for t, p, s in current(130)
              if s >= 40 and (s > 41 or t <= 5) and (t, s) != (5, 40)}
    removed = set()
    for t, p, s in before:
        if t+s != 46:
            continue
        # Equality fixes d=9-max(1,i) on each label of size i.
        # a quads and b triples give excess 2a+b. A positive
        # of size two contributes one unit of degree loss.
        hist = [(a, b) for a, b in product(range(5), range(7))
                if 3*a+2*b+(34-t-p-a-b) == 12 and 34-t-p >= a+b and 11*a+2*b <= 16]
        assert hist and all(2*a+b == s+2*t+p-68 for a, b in hist)
        if all(b == 5 for _, b in hist):
            removed.add((t, p, s))
    assert removed == {(3, 24, 43), (4, 23, 42), (5, 22, 41)}
    assert len(before) == 73 and len(before-removed) == 70
    print('profiles, removed, remaining', len(before), sorted(removed), len(before-removed))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    pair(leaf())
    profiles()
