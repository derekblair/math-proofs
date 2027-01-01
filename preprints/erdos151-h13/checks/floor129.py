"""Check the exceptional 66-edge cut and recount both sparse columns.

Use cut66.py for coverage and signatures66.cpp for the other tables.
The one-table search here imposes no pair-union constraint.
"""
from ast import literal_eval
from itertools import combinations
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut66 import FAMILY, BASES, CORES, SPECIAL
from floor127 import departures
from floor_extensions import independent_sets, vertices
from joint_limits import current, external_pass
from seven_extensions import maximal


def lines():
    assert set(BASES) == departures(18, 32, 5, 4, 50,
                                    dict(enumerate([8, 11, 15, 20, 25, 31, 38], 11)))
    assert set(CORES) == departures(25, 66, 6, 8, 90,
                                    dict(enumerate([24, 30, 37, 44, 51, 57, 66], 17)))
    for d, low in enumerate((93, 84, 76, 66), 5):
        for c in range(low, 133):
            assert 2*c+2*d*d+2*((d, c) == (8, 66)) >= 12*d+166
    assert 34*166-(34-12)*256 == 12
    print('cut windows', len(BASES), len(CORES), 'required deletions at 128', 6)


def stored(file, name):
    text = (FAMILY/f'Ramsey{file}.lean').read_text()
    raw = text.split(f'def {name} :', 1)[1].split(':=', 1)[1]
    return tuple(literal_eval(raw[:raw.index(']')+1].strip()))


def force(rows, sets):
    need = [0]*8
    for j in range(7, 0, -1):
        for s in sets[j]:
            meets = [s & x for x in rows]
            total = meets.count(0)+j
            if total > 8:
                return None
            if total == 8:
                for i, x in enumerate(meets):
                    if x.bit_count() == 1:
                        need[i] |= x
    return tuple(need)


def special():
    assert stored('Union66', 'exceptional') == SPECIAL
    enlarged = stored('Forced66', 'enlarged')
    required = stored('Forced66', 'required')
    sets = independent_sets(SPECIAL, 7)
    masks = sorted(m for group in sets for m in group if maximal(SPECIAL, m))
    tags = [sum(1 << j for j, s in enumerate(sets[7]) if not m & s) for m in masks]
    assert all(tags)  # Repetition is impossible even without a union bound.
    tails = [sum(1 << j for j in range(i+1, len(tags)) if not t & tags[j])
             for i, t in enumerate(tags)]

    def visit(pool, selected):
        if len(selected) == 8:
            yield selected
        elif len(selected)+pool.bit_count() >= 8:
            for i in vertices(pool):
                yield from visit(pool & tails[i], selected+(masks[i],))

    tuples = list(visit((1 << len(tags))-1, ()))
    passed = [(xs, force(xs, sets)) for xs in tuples]
    assert [(xs, req) for xs, req in passed if req is not None] == [(enlarged, required)]
    assert min((x | y).bit_count() for x, y in combinations(enlarged, 2)) == 11
    assert sum(m.bit_count() for m in required) == 55
    assert enlarged == (required[0] | 1 << 12,) + required[1:]
    assert force(required, sets) == required
    print('exceptional rows', len(masks), 'sevens', len(sets[7]), 'pair lists', len(tuples),
          'full lists', 1, 'forced', 55, 'optional', (0, 12))
    assert 66+8+55 == 129
    return required


def copy(required):
    base = stored('34', 'base34')
    text = (FAMILY/'RamseyCopy66.lean').read_text().split('def numbering : List Slot :=')[1]
    # The search also has a local base34 on eighteen vertices.
    assert 'matchesOrder exceptional required _root_.Erdos151.base34 numbering' in text
    assert 'bitGraph 34 _root_.Erdos151.base34 i j' in text
    order = [33 if name == 'root' else int(i)+(25 if name == 'spoke' else 0)
             for name, i in re.findall(r'(inner|spoke|root) *(\d*)', text.split(']')[0])]
    assert sorted(order) == list(range(34))

    def edge(i, j):
        if j < i:
            return edge(j, i)
        if j < 25:
            return SPECIAL[i] >> j & 1
        if j == 33:
            return int(25 <= i < 33)
        return required[j-25] >> i & 1

    assert len(base) == 34 and sum(x.bit_count() for x in base) == 258
    for i, x in enumerate(order):
        assert base[i] == sum(edge(x, y) << j for j, y in enumerate(order))
    cuts = [i for i, row in enumerate(base) if row.bit_count() == 8
            and sum(base[j].bit_count() for j in vertices(row)) == 63]
    assert cuts == [28, 33]
    print('base34 ordered entries', 34**2, 'roots leaving 66', cuts)


def census():
    total = 0
    for e in (128, 129, 130):
        old = {v for v in current(e) if v[2] >= 40 or e == 130}
        keep = {(t, p, s) for t, p, s in old if e > 128 and s >= 40 and
                (e > 129 or s > 40 or t < 6 or (t == 6 and p <= 18))}
        ext = {v for v in old if external_pass(v) and v[2] != 39}
        assert (len(old), len(ext), len(keep)) == {
            128: (288, 286, 0), 129: (186, 185, 175), 130: (85, 83, 83)}[e]
        assert keep <= ext
        print(e, 'source removed', len(old-keep), 'external removed', len(ext-keep),
              'remaining in both', len(keep))
        total += len(keep)
    assert total == 258 and 8*8+67 == 131


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    lines()
    copy(special())
    census()
