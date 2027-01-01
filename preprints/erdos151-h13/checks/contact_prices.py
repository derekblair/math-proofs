"""Check the 126-edge prices retaining the marks seen from blanks."""
from math import comb
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from local_prices import current as before, gain
from triple_partitions import external_pass


def local():
    path = Path(__file__).resolve().parents[3] / 'lean/MathProofs/Erdos151/RamseyContactPrices.lean'
    rows = re.findall(r'\| (\d+), (\d+) => ⟨(\d+), (\d+), (\d+), (\d+)⟩', path.read_text())
    table = {(i, d): weights for i, d, *weights in (map(int, row) for row in rows)}
    assert len(rows) == len(table) == 14
    assert table.keys() == {(i, d) for d in range(5, 9) for i in range(10-d)}
    pairs = tight = 0
    for (i, d), (h, z, c, b) in table.items():
        need = 8*d + {5: 93, 6: 83, 7: 74, 8: 65}[d] - 126
        assert d*h + 3*b + 578*d + 929*(i == 1) <= (
            z*need + c*(6-i) + 232*gain(i, d) + 4791 + 10*(i == 0) + 185*i)
        for (j, k), (a, u, v, f) in table.items():
            if i+j > 6:
                continue
            weight = comb(6-i-j, 2) + i*(9-i)//2 + j*(9-j)//2 - 14
            assert weight == (i-1)*(j-1)
            charge = j*(i == 0) + i*(j == 0)
            cost = 232*weight + z*(8-k) + c*j + u*(8-d) + v*i + 116*charge
            cap = h + b*(j == 0) + a + f*(i == 0) + 148*(i == j == 3)
            assert cost <= cap
            pairs += 1
            tight += cost == cap
    assert pairs == 191
    print('types', len(table), 'ordered pairs', pairs, 'tight', tight)


def shortfall(t, p, s, mass):
    contacts = 6*t
    if t >= 4:
        contacts = max(contacts, (t-4)*p + 72 - 12*t)
    return 103170 + 2078*t + 929*p + 116*contacts - 3433*s - 74*mass


def scalar():
    assert 116*1038 + 578*252 - 34*4791 == 103170
    assert (116*18-10, 116*28+185) == (2078, 3433)
    tested, gaps = 0, []
    for p in range(16, 25):
        excess = p-16
        for r in range(excess+1):
            # Allow every triple count up to the excess and even odd masses.
            for mass in range(r*r//2+1):
                tested += 1
                gap = shortfall(6, p, 40, mass)
                if p >= 19:
                    assert gap == 1161*p - 21682 - 74*mass
                    assert r*r + 24 <= 11*excess
                    gaps.append(gap)
    assert min(gaps) == 81
    print('six blanks at forty incidences', tested, 'cases, minimum gap from nineteen', min(gaps))


def current(e):
    for t, p, s in before(e):
        if e == 126 and s <= 41:
            excess = s+2*t+p-68
            assert 0 <= excess <= 8
            if shortfall(t, p, s, 2*(excess*excess//4)) > 0:
                continue
        yield t, p, s


def census():
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == ({(6, 19, 40)} if e == 126 else set())
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(old-new))
    assert source == [402, 392, 310, 201, 94] and sum(source) == 1399
    assert external == [401, 390, 308, 200, 94] and sum(external) == 1393
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    local()
    scalar()
    census()
