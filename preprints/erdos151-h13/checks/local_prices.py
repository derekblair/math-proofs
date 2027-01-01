"""Local integer comparisons and the long-row inventory, §§420–425."""
from itertools import product
from math import comb
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from six_places import current as before
from triple_partitions import external_pass


def prices():
    # Read only the four proposed multipliers. Check their domain and
    # recompute both inequalities independently, using signed products.
    path = Path(__file__).resolve().parents[3] / 'lean/MathProofs/Erdos151/RamseyLocalPrices.lean'
    rows = re.findall(r'\| (\d+), (\d+) => ⟨(\d+), (\d+), (\d+), (\d+)⟩', path.read_text())
    table = {(i, d): weights for i, d, *weights in (map(int, row) for row in rows)}
    assert len(rows) == len(table) == 14
    assert table.keys() == {(i, d) for d in range(5, 9) for i in range(10-d)}
    return table


def gain(i, d):
    return [7*(8-d), 3*(8-d), 0, 2*(d-5), 6][i]


def local(table):
    floors = {28: 93, 27: 83, 26: 74, 25: 65}
    pairs = tight = 0
    for (i, d), (h, z, c, b) in table.items():
        need = 8*d + floors[33-d] - 126
        assert need == 11-d+(d == 5)
        assert d*h + 3*b + 287*d + 312*(i == 1) <= (
            z*need + c*(6-i) + 172*gain(i, d) + 1927 + 69*(i == 0) + 369*i)
        for (j, k), (a, u, v, f) in table.items():
            if i+j > 6:
                continue
            pairs += 1
            weight = (i-1)*(j-1)
            assert weight == comb(6-i-j, 2) + i*(9-i)//2 + j*(9-j)//2 - 14
            left = 172*weight + z*(8-k) + c*j + u*(8-d) + v*i
            right = h + b*(j == 0) + a + f*(i == 0) + 136*(i == j == 3)
            assert left <= right
            tight += left == right
    print('types', len(table), 'ordered pairs', pairs, 'tight', tight)
    assert pairs == 191


def scalar():
    # Eliminate the ordered edge sum and the gain in the opposite order
    # to the text. Allow every integral mass satisfying the square bound,
    # even odd masses and every possible split of the excess.
    assert 86*(2*2380-3722)+287*252-34*1927 == 96074
    assert (86*18-69, 369+86*28) == (1479, 2777)
    tested = 0
    for t, p in product(range(35), repeat=2):
        excess = 2*t+p-28
        if not 0 <= excess <= 8:
            continue
        for r in range(excess, -1, -2):
            for w in range(r*r//2+1):
                tested += 1
                shortfall = 96074+1479*t+312*p-2777*40-68*w
                assert shortfall == 855*t+312*excess-6270-68*w
                if shortfall <= 0:
                    assert t <= 6 or (t, p) == (7, 14)
    print('scalar cases at forty incidences', tested)


def current(e):
    for t, p, s in before(e):
        if e == 126 and s <= 41:
            excess = s+2*t+p-68
            assert 0 <= excess <= 8
            # Maximize the even ordered triple mass allowed by Mantel.
            cap = 2*(excess*excess//4)
            if 96074+1479*t+312*p > 2777*s+68*cap:
                continue
        yield t, p, s


def census():
    source, external = [], []
    excluded = {(7, p, 40) for p in range(15, 18)} | {(8, p, 40) for p in range(12, 16)}
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        cut = old-new
        assert new <= old and cut == (excluded if e == 126 else set())
        if e == 126:
            assert (7, 14, 40) in new
            assert set(filter(external_pass, cut)) == cut-{(8, 15, 40)}
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(cut), 'still external', sorted(new-set(filter(external_pass, new))))
    assert source == [403, 392, 310, 201, 94] and sum(source) == 1400
    assert external == [402, 390, 308, 200, 94] and sum(external) == 1394
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    local(prices())
    scalar()
    census()
