"""Check the slope-twelve count, the applications of the walk bound,
and the sparse census. The catalogue calculation is in forced83.py.
"""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut_limits import amount, current as before, payments
from triple_partitions import external_pass


def slope():
    # Every edge is counted once for each closed-neighborhood deletion
    # that misses it. For edge uv this is 27-d(u)-d(v) times.
    floors = (61, 53, 46, 39)
    degrees = range(4, 8)
    costs = [2*c+2*d*d-12*d-92 for d, c in zip(degrees, floors)]
    assert costs == [14, 4, 0, 0]
    kept = []
    for a, b, c in product(range(28), repeat=3):
        hist = (a, b, c, 27-a-b-c)
        if min(hist) < 0 or sum(i*d for i, d in zip(hist, degrees)) != 166:
            continue
        room = 27*83-sum(i*(d*d+f) for i, d, f in zip(hist, degrees, floors))
        assert 2*room == 6-sum(i*z for i, z in zip(hist, costs))
        if room >= 0:
            kept.append((hist, room))
    assert kept == [((0, 0, 23, 4), 3), ((0, 1, 21, 5), 1)]
    # Six other degree-six vertices can lose neighbors to a tight
    # deletion. A vertex adjacent to its root has no common neighbor.
    walks = [loss for loss in product(range(3), repeat=6)
             if min(6-m for m in loss) >= 5 and loss.count(1) <= 1]
    assert len(walks) == 7 and max(map(sum, walks)) == 1
    print('degree counts (4,5,6,7) and unused edges', kept)


def fork(e):
    # Enumerate all payment patterns, even if no double is required.
    need = 129-e
    tried = duplicates = 0
    for weights in payments(2*need, 0):
        if any(w > 3 for w in weights):
            continue
        full = (1 << len(weights))-1
        halves = [u for u in range(full+1) if amount(weights, u) == need]
        leaves = [u for u in range(full+1) if amount(weights, u) >= need]
        for a, b, u, v in product(halves, halves, leaves, leaves):
            tried += 1
            # A trip from an end through a payer reaches every other
            # triple met by the same payer. Count only these six triples.
            masks = (a, full ^ a, b, full ^ b, u, v)
            tight = [e-48+2+amount(weights, r) == 83 for r in masks]
            assert all(tight[:4])
            if any(sum((r & s).bit_count() for j, s in enumerate(masks) if j != i) > 1
                   for i, r in enumerate(masks[:4])):
                duplicates += 1
                continue
            assert u == v == 0 and all(tight) and e == 129
            # Keep exclusive neighbors of the six tight vertices and
            # all neighbors of the center. The seven sets are disjoint.
            assert 6*(6-1)+6 > 34
    assert tried and tried-duplicates == int(e == 129)
    print('fork', e, 'patterns', tried, 'two walks', duplicates,
          'disjoint neighborhoods', tried-duplicates)


def path():
    # With at most one exception, one partition gives at most 39
    # incidences. Two different center blocks each need at least three
    # triples. Check every possible bipartite graph of the smaller size.
    assert 36+3 < 34-8+2*7
    sizes = {(a, b) for a in range(3, 8) for b in range(a, 8) if a+b <= 7}
    assert sizes == {(3, 3), (3, 4)}
    for a in range(1, 3):
        pairs = list(product(range(a), range(a, 3)))
        for mask in range(1 << len(pairs)):
            edges = [p for i, p in enumerate(pairs) if mask >> i & 1]
            degrees = [sum(x in p for p in edges) for x in range(3)]
            if max(degrees) >= 2:
                assert sorted(degrees) == [1, 1, 2]

    # A missed triple sees all payers. An isolate needs four units.
    # Each leaf of the smaller block needs two.
    triple = double = 0
    for weights in payments(4, 1):
        if max(weights) > 3:
            continue
        masks = range(1 << len(weights))
        assert all(m.bit_count() >= 2 for m in masks if amount(weights, m) >= 4)
        for u, v in product(masks, repeat=2):
            if min(amount(weights, u), amount(weights, v)) >= 2:
                assert u.bit_count()+v.bit_count() >= 2
                triple += 1
    # A missed double pays one unit itself. Of the remaining payers,
    # at most one is common to both leaves (they share the center).
    # That payer sees both leaves, hence has degree at least six
    # by the earlier common-neighbor bound with the center.
    for weights in payments(3, 1):
        for u, v in product(range(1 << len(weights)), repeat=2):
            if (u & v).bit_count() > 1 or amount(weights, u & v) > 2:
                continue
            low = min(amount(weights, u), amount(weights, v))
            if low >= 2:
                assert u & v and 127-48+2+low == 83
                double += 1
    assert triple and double
    print('two leaves, missed triple', triple, 'missed double', double)


def current(e):
    for t, p, s in before(e):
        if s+2*t+p <= 74:
            yield t, p, s


def census():
    empty = {(t, 27-t, 48-t) for t in range(3, 6)}
    one = {(t, 26-t, 49-t) for t in range(3, 7)}
    removed = {127: empty | one | {(2, 24, 47)}, 128: empty | one, 129: empty}
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        lost = old-new
        assert new <= old and lost == removed.get(e, set())
        assert all(s+2*t+p == 75 for t, p, s in lost) and all(map(external_pass, lost))
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
    assert source == [398, 369, 293, 194, 91] and sum(source) == 1345
    assert external == [397, 367, 291, 193, 91] and sum(external) == 1339
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    slope()
    for edges in (127, 128, 129):
        fork(edges)
    path()
    census()
