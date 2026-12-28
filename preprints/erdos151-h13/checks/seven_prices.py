"""Two bounds on the degree-seven doubles at 126 edges and seven blanks."""
from math import comb
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from contact_prices import current as before
from local_prices import gain
from triple_partitions import external_pass


# Scale, degree cost, three label allowances, adjustment per degree-seven
# double, and adjustment per unordered edge between degree-seven doubles.
TERMS = {
    'false': (30, 102, (705, 765, 761), 64, 0),
    'true': (48, 24, (66, 138, 340), -46, 12),
}


def local():
    path = Path(__file__).resolve().parents[3] / 'lean/MathProofs/Erdos151/RamseySevenPrices.lean'
    rows = re.findall(r'\| (false|true), (\d+), (\d+) => ⟨(\d+(?:, \d+){5})⟩', path.read_text())
    table = {(mode, int(i), int(d)): tuple(map(int, weights.split(', ')))
             for mode, i, d, weights in rows}
    types = {(i, d) for i in range(3) for d in range(5, 9) if i+d <= 9}
    assert len(rows) == len(table) == 22
    assert table.keys() == {(mode, i, d) for mode in TERMS for i, d in types}
    for mode, (q, delta, base, adj, edge) in TERMS.items():
        pairs = tight = 0
        for i, d in types:
            h, z, c, b, r, u = table[mode, i, d]
            need = 8*d + {5: 93, 6: 83, 7: 74, 8: 65}[d] - 126
            assert need == 11-d+(d == 5)
            bonus = base[i] + adj*((i, d) == (2, 7))
            assert d*h + 3*b + u + delta*d <= (
                z*need + c*(6-i) + r*((need+1)//2) + q*gain(i, d) + bonus)
            for j, k in types:
                a, w, f, g, s, v = table[mode, j, k]
                product = comb(6-i-j, 2) + i*(9-i)//2 + j*(9-j)//2 - 14
                assert product == (i-1)*(j-1)
                left = (q*product + z*(8-k) + c*j + r*((9-k)//2)
                        + w*(8-d) + f*i + s*((9-d)//2))
                right = (h + b*(j == 0) + u*(k == 5) + a + g*(i == 0) + v*(d == 5)
                         + q*(i == j == 0) + edge*(i == j == 2 and d == k == 7))
                assert left <= right
                pairs += 1
                tight += left == right
        assert pairs == 121
        print('scale', q, 'types', len(types), 'ordered pairs', pairs, 'tight', tight)


def shortfall(mode, n, mass, blank_edges):
    # Section 423 counts ordered products. Its lower bound after removing
    # twice the gain is 44, or 22 when every edge is counted once.
    signed = 1038 + 18*7 - 28*40
    assert signed == 44
    q, delta, base, adj, edge = TERMS[mode]
    allowance = sum(count*b for count, b in zip((7, 14, 13), base))
    return q*(signed//2-blank_edges) + delta*252 - allowance - adj*n - (edge//2)*mass


def cases():
    # Zero excess determines the label counts. Permit odd masses too.
    doubles = 34-7-14
    assert 14 + 2*doubles == 40
    for n in range(doubles+1):
        for mass in range(n*(n+19)//7+1):
            for blank_edges in range(3*7//2+1):
                yield (shortfall('false', n, mass, blank_edges),
                       shortfall('true', n, mass, blank_edges))


def scalar():
    for n in range(14):
        for mass in range(n*(n+19)//7+1):
            assert shortfall('false', n, mass, 10) == 526-64*n
            assert shortfall('true', n, mass, 10) == 46*n-190-6*mass
    gaps = [max(pair) for pair in cases()]
    assert min(gaps) > 0
    print('seven blanks at forty incidences', len(gaps), 'cases, minimum gap', min(gaps))


def current(e):
    for t, p, s in before(e):
        if (e, t, p, s) == (126, 7, 14, 40) and all(max(pair) > 0 for pair in cases()):
            continue
        yield t, p, s


def census():
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == ({(7, 14, 40)} if e == 126 else set())
        if e == 126:
            assert all(t <= 6 and (t < 6 or p <= 18) for t, p, s in new if s == 40)
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(old-new))
    assert source == [401, 392, 310, 201, 94] and sum(source) == 1398
    assert external == [400, 390, 308, 200, 94] and sum(external) == 1392
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    local()
    scalar()
    census()
