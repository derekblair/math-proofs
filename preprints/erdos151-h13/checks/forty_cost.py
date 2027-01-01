"""Replay the 40-incidence bound from vertex profiles and small graph counts."""
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from complementary_triples import CASES, FLOORS
from rounded import after_floor39


def gain(i, d):
    return (9-i)*comb(6-i, 2)+d*(i*(9-i)//2-7)-70-9*(i == 0)+14*i


def cost(d):
    return FLOORS[33-d]+d*d-6*d-81


def local():
    # Ordered lengths. Charge a loss even if the two long rows do not
    # actually leave 26 vertices. Each row has at least six incidences.
    rows = [r for r in product(range(6, 9), repeat=6) if sum(r) <= 41]
    losses = [sum(a == b == 8 for a, b in combinations(r, 2)) for r in rows]
    assert (len(rows), sum(losses), max(losses)) == (294, 75, 1)
    floors = {22: 42, 23: 49, 24: 56, **FLOORS}
    for a, b in product(range(6, 9), repeat=2):
        for common in range(min(a, b)+1):
            n = 38-a-b+common
            if n >= 29:
                continue  # forbidden by the cap-seven cutoff
            lost = 1 if n == 26 and a == b == 8 else 0
            assert 18*n <= 2*(floors[n]-lost)+320+2*(a == b == 8)
    kinds = 0
    for d in range(5, 9):
        for i in range(10-d):
            kinds += 1
            u, f, z = i >= 2, d == 5, i == 4
            q, w = u*(d-5), max(i-1, 0)
            assert u <= q+f and 4*u+3*f <= cost(d)+2*q
            assert 24+3*q+2*w+4*z <= gain(i, d)+3*d+11*u+2*f
    for t, k in product(range(4, 9), range(5)):
        assert (t-4)*k+12 <= (2*t-4 if k == 4 else t)+2*t
    print('ordered lengths', len(rows), 'one allowance', sum(losses), 'vertex cases', kinds)


def five_vertices():
    # Directly list all graphs on five triples. Test common neighbors
    # in this induced graph only, using the weakest degree-six bounds.
    pairs = list(combinations(range(5), 2))
    kept = []
    for bits in range(1 << len(pairs)):
        adj = [set() for _ in range(5)]
        for j, (x, y) in enumerate(pairs):
            if bits >> j & 1:
                adj[x].add(y)
                adj[y].add(x)
        if all(len(adj[x] & adj[y]) <= (0 if y in adj[x] else 2) for x, y in pairs):
            kept.append(bits.bit_count())
    assert max(kept) == 5
    print('five-vertex graphs', 1 << len(pairs), 'retained', len(kept), 'max edges', max(kept))


def profiles(t, p):
    # Multisets of ambient degrees separately for each label size.
    # Keep the degree sum and the original deletion budget. Do not
    # assume the support inequalities when generating the profiles.
    u = 34-t-p
    for z in range(3):
        r = 5-2*z
        sizes = t, p, u-r-z, r, z
        assert sum(sizes) == 34 and sum(i*k for i, k in enumerate(sizes)) == 40
        choices = []
        for i, k in enumerate(sizes):
            choices.append([(sum(ds), sum(map(cost, ds)), sum(gain(i, d) for d in ds))
                            for ds in combinations_with_replacement(range(5, min(8, 9-i)+1), k)
                            if sum(map(cost, ds)) <= 18 and 8*k-sum(ds) <= 20])
        by_sum = {}
        for d, c, g in choices[1]:
            by_sum.setdefault(d, []).append((c, g))
        for a, b, c, d in product(choices[0], *choices[2:]):
            support = b[0]+c[0]+d[0]
            for fee, payment in by_sum.get(252-a[0]-support, ()):
                if a[1]+b[1]+c[1]+d[1]+fee <= 18:
                    yield z, support-5*u, a[2]+b[2]+c[2]+d[2]+payment


def relaxed(t, u, cap, contacts):
    # Independently test the weaker hypotheses used in the scalar
    # lemma. Minimum gain on the support may be lower here than for
    # an actual degree profile. Eliminate f for a finite Q range.
    top = (cap+82-10*t-contacts)//2
    feasible = []
    for q in range((3*top+19*u-174)//5+1):
        for f in range((18+2*q-4*u)//3+1):
            if u > q+f:
                continue
            minimum = max(0, 70+3*q-9*u-2*f)
            if minimum > top:
                continue
            assert minimum+4 > top  # no four marks
            need = 10*t+contacts+2*minimum-82
            assert (u == 7 and need >= 72) or (u == 8 and q <= 10 and need >= 77)
            feasible.append((q, f, minimum))
    assert feasible == {5: [], 6: [(7, 1, 26)],
                        7: [(8, 0, 22), (9, 0, 25), (9, 1, 23), (10, 2, 24)]}[t]


def check_cases():
    for t in range(5, 8):
        p, u, W = 33-2*t, t+1, t+6
        group_contacts = min(sum(2*t-4 if k == 4 else t for k in groups)
                             for groups in combinations_with_replacement(range(5), 6)
                             if sum(groups) == p)
        assert group_contacts == (t-4)*p+72-12*t
        results = list(profiles(t, p))
        floor = min(g-4*z for z, q, g in results)
        assert floor >= (29, 26, 22)[t-5]
        cap = W*W//2
        relaxed(t, u, cap, group_contacts)
        lower = 2*(2380+9*t+floor-14*40)-3722-8*t+group_contacts
        through = []
        for z, q, g in results:
            need = lower+2*(g-floor)
            if need > cap:
                continue
            assert z == 0 and t in (6, 7)
            through.append(q)
            M = min(u*u//2, (20*u+(2*u-9)*q)//8)
            assert need > 2*M+20
        assert (len(results), len(through), set(through)) == {
            5: (224, 0, set()), 6: (257, 1, {7}), 7: (229, 7, {8, 9})}[t]
        print('t p', t, p, 'profiles', len(results), 'min gain less 4z', floor,
              'contacts', group_contacts, 'weight floor/cap', lower, cap,
              'through cap', len(through), 'Q', sorted(set(through)))


def census():
    before, after, external = [], [], []
    for e in range(126, 131):
        rows = {(t, p, s) for t, p, s in after_floor39(e)
                if (e != 126 or (s >= 40 and s+2*t+p <= 76)) and s+2*t+p-68 != CASES.get(e)}
        removed = {(t, p, s) for t, p, s in rows if e == 126 and s == 40 and 2*t+p > 32}
        if e == 126:
            assert removed == {(5, 23, 40), (6, 21, 40), (7, 19, 40)}
        before.append(len(rows))
        rows -= removed
        after.append(len(rows))
        external.append(sum(t != 8 or p < 15 or (p == 15 and s >= 42) for t, p, s in rows))
    assert sum(before) == 1522
    assert after == [454, 430, 326, 210, 99] and sum(after) == 1519
    assert external == [448, 423, 321, 208, 99] and sum(external) == 1499
    print('source', after, sum(after), 'with eight-blank exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    local()
    five_vertices()
    check_cases()
    census()
