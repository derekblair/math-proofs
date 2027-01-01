"""Check the stronger surplus and enumerate every order histogram at six blanks."""
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from budget_rows import EARLIER, LINES, FAMILY


def main():
    source = (FAMILY/'RamseyEdges.lean').read_text()
    row = source.split('def coefficients', 1)[1].split('| 7 =>', 1)[1].split(']', 1)[0]
    bounds = [int(s) for s in re.findall(r'\((\d+),', row)]
    for n, e, _ in LINES:
        bounds[n] = e+1
    old = [max(0, b+187-10*n) for n, b in enumerate(bounds)]
    for n, e, _ in EARLIER:
        assert e+1 > bounds[n]
        bounds[n] = e+1
    new = [b+187-10*n for n, b in enumerate(bounds[:29])]
    assert min(new[:24]) >= 5 and new[24:] == [3, 2, 0, 0, 0]
    assert old[24:29] == [1, 2, 0, 0, 0]
    print('cap seven at 22 to 28', bounds[22:29], 'surplus', new[22:])
    body = (FAMILY/'RamseyEndpointLists.lean').read_text().split('def at131 :', 1)[1].split(']', 1)[0]
    assert re.findall(r'\(6,(\d+),(\d+)\)', body) == [('18', '38')]
    t, p, s = 6, 18, 38
    assert s-p == 2*(34-t-p)
    total = 15*4 + sum(k*comb(6-i, 2) for i, k in enumerate((t, p, 34-t-p)))
    w = s+t-34
    need = 2589+9*t+3*p-(14*131+22*s+9*(306-262-s-t)+t)
    assert (total, w, need) == (390, 10, 21)
    # A member below 24 would itself exceed the slack. Every multiset of
    # the remaining orders is visited once. A gain of three forces H >= 24,
    # so two different pairs already have positive old surplus by §132.
    passed = []
    for orders in combinations_with_replacement(range(24, 29), 15):
        if sum(orders) != total:
            continue
        heavy = need + sum(new[n] for n in orders)
        if heavy > w*w//4 or (heavy >= 24 and sum(old[n] for n in orders) < 2):
            continue
        assert min(orders) >= 25 and orders.count(25) <= 2
        passed.append(tuple(orders.count(n) for n in range(25, 29)))
    assert sorted(passed) == [(0, 15, 0, 0), (1, 13, 1, 0), (2, 11, 2, 0), (2, 12, 0, 1)]
    print('counts at 25 to 28', sorted(passed))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
