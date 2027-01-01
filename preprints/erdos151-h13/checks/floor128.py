"""Scalar, mark and pocket checks for Sections 678 onward.

For the eight graph searches run cut75.py and decode75.py separately.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut75 import FAMILY, WINDOW
from floor127 import departures
from joint_limits import current as previous, external_pass


def cuts():
    floors = {18: 30, 19: 37, 20: 44, 21: 51, 22: 57, 23: 66}
    actual = departures(26, 75, 6, 8, 104, floors)
    assert actual == set(WINDOW)
    print('26/75', sorted(actual))
    assert [(q, 25-q, 75-c-(25-q)) for q, c in WINDOW if c in (39, 46)] == [
        (20, 5, 24), (19, 6, 30)]
    for slope, intercept, exception, need in [(10, 180, 7, 12), (14, 150, 8, 10)]:
        for d, floor in enumerate((93, 84, 75, 66), 5):
            for c in range(floor, 128):
                assert slope*d+intercept <= 2*c+2*d*d+2*(d == exception and c == floor)
        assert 34*intercept-(34-slope)*254 == 2*need
        print('degree', exception, 'minimum cuts at 127', need)
    assert 24*254 < 34*180 <= 24*256
    assert [d*8+c for d, c in enumerate((93, 84, 76, 66), 5)] == [133, 132, 132, 130]


def doubles():
    pairs = list(combinations(range(6), 2))
    counts = Counter()
    for labels in combinations(pairs, 8):
        f = [sum(i in a for a in labels) for i in range(6)]
        assert sum(f) == 16 and all(5*i <= i*i+6 for i in f)
        possible = [(a, b) for a, b in combinations(labels, 2) if set(a).isdisjoint(b)]
        assert 2*len(possible) == 72-sum(i*i for i in f) <= 28
        # Any triangle of disjoint labels forbids one of its edges.
        # Each possible edge has only one complementary pair.
        triangles = [(a, b, c) for a, b, c in combinations(labels, 3)
                     if len(set(a+b+c)) == 6]
        assert len(possible)-len(triangles) <= 12
        counts[len(possible)-len(triangles)] += 1
    print('eight distinct doubles, maximum edges', sorted(counts.items()))
    assert sum(counts.values()) == 6435 and max(counts) == 12
    assert max(m for m in range(0, 57, 2) if 3*m <= 28+48) == 24


def triple():
    # Fix which a doubles the triple sees. At most one other double
    # sees two or more of these, by the three-mark private capacity.
    edges = list(combinations(range(6), 2))
    hist = Counter()
    for bits in range(1 << len(edges)):
        adj = [0]*6
        for i, (u, v) in enumerate(edges):
            if bits >> i & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        if any(adj[u] & adj[v] for u, v in edges if adj[u] >> v & 1):
            continue
        for a in range(4):
            B = (1 << a)-1
            if any(mask & B for mask in adj[:a]):
                continue
            if sum((mask & B).bit_count() >= 2 for mask in adj[a:]) > 1:
                continue
            w = 4*a+2*bits.bit_count()
            assert w <= 24
            hist[a] += 1
    print('six doubles and a triple by neighbor count', sorted(hist.items()))
    assert 1040+18*3+2*(12+2) > 28*39+24+4


def short():
    # Fix the short group at mark zero. Allow all choices of the eight
    # doubles before requiring that each good six has only six partners.
    g = [3]+[4]*5
    counts = Counter()
    for labels in combinations(list(combinations(range(6), 2)), 8):
        partners = [{b if i == a else a for a, b in labels if i in (a, b)} for i in range(6)]
        r = [len(ps)+n for ps, n in zip(partners, g)]
        if min(r) < 6 or max(r) > 8:
            continue
        missed = {j for i in range(6) if r[i] == 8 for j in range(6) if j != i and j not in partners[i]}
        good = [i for i in range(1, 6) if r[i] == 6 and i not in missed]
        assert sum(r) == 39 and len(good) >= 2
        counts[tuple(sorted(r))] += 1
        for i in good:
            b, c = partners[i]
            # The three other private pairs cost at least their
            # group sizes minus three. Retain the two partner costs.
            need = (23-4-g[b]-g[c]-3)+(2*(3+g[b])-4)+(2*(3+g[c])-4)
            assert need-18 == 2+g[b]+g[c]
            supply = sum(sum(set(u).isdisjoint((i, j)) for u in labels) for j in (b, c))
            assert supply == 14-r[b]-r[c]+g[b]+g[c]
            if need-18 <= supply:
                assert r[b] == r[c] == 6
        assert any(r[j] > 6 for i in good for j in partners[i])
    for k in (2, 3):
        assert 2*k+3-k*(k-1)//2 == 6 and 6+3 > 8
    print('eight doubles, one deficient group', sorted(counts.items()))


def blanks():
    for i, d in product(range(2), range(9)):
        gain = (7 if i == 0 else 3)*(8-d)
        assert gain > 2 or d == 8
    assert 28*39+24+4-(1040+18*3+2*12) == 2
    assert 8*8+66 == 130
    assert [e-8*8 for e in (130, 131)] == [66, 67]
    # Tight links to an independent seven require seven owners
    # and eight doubles. A degree-six label has five leaf labels.
    cases = [(a, b) for a in range(8) for b in range(16)
             if a+b == 15 and a+2*b <= 23]
    assert cases == [(7, 8)]
    # Label 0 at center, labels 1..5 at leaves and label 6 last.
    # The five leaves have no possible edge among themselves.
    options = [p for p in combinations(range(1, 7), 2) if 6 in p]
    stars = list(combinations(options, 3))
    assert len(stars) == 10
    for rest in stars:
        required = {('label', 6)}
        for b, _ in rest:
            required.update([('owner', b), ('double', b)])
        assert len(required) == 7
    assert min(23-5, 24-6) == 18
    print('tight pocket stars', len(stars), 'required last degree', 7)


def census():
    source, external = [], []
    for e in range(127, 131):
        old = set(previous(e))
        new = {z for z in old if e >= 128 and (e == 130 or z[2] >= 40)}
        source.append(len(new))
        external.append(sum(external_pass(z) and z[2] != 39 for z in new))
        print(e, 'removed', len(old-new), 'retained', len(new), 'external', external[-1])
    assert source == [0, 288, 186, 85] and sum(source) == 559
    assert external == [0, 286, 185, 83] and sum(external) == 554
    rows = literal_eval((FAMILY/'RamseyEndpointLists.lean').read_text().split(
        'def at131 : List Counts :=')[1].split('def at132')[0].strip())
    left = {z for z in rows if z[0] < 6 and z[2] >= 39 and (z[2] > 39 or z[0] <= 3)}
    saturated = {z for z in left if z[0]+z[2] == 44}
    no_quad = {z for z in saturated if z[1] >= 23 and z[2]+2*z[0]+z[1] >= 70}
    assert (len(left), len(saturated), len(no_quad)) == (24, 15, 5)
    assert 346+2 < 262+2*44 and 26-2*2 == 22
    assert 'def only132 : List Counts := [(2,24,40)]' in (FAMILY/'RamseyEndpoint128.lean').read_text()
    print('sparse', sum(source), sum(external), 'saturated 131', len(saturated), 'no quad', sorted(no_quad))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    cuts()
    doubles()
    triple()
    short()
    blanks()
    census()
