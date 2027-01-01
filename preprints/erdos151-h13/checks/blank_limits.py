"""One or two triples among the positive vertices at 39 incidences."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from forty_limits import current as before
from six_places import gain
from triple_partitions import external_pass


def ledgers():
    tested = 0
    for d in range(5, 9):
        for i in range(10-d):
            b = 3*(i == 4) + (i == 3 and d == 6)
            outside = (8-d)*(i <= 1)
            assert 3*outside+2*b <= gain(i, d)
            assert gain(i, d)+3*d >= 24 or i >= 2
            tested += 1
        assert (274-254)//2-d >= 2
    assert 1040+18*5-28*39 == 38
    for p, mass, offset in [(21, 256, 108), (20, 254, 127)]:
        n = 34-5-p
        contacts = (5-4)*p+72-12*5
        assert offset == 24*n+3*mass-816-(50+contacts+5-52)
        assert 10-n == p-19
    # With a quad, each positive neighbor costs two places and the
    # other seven units of weight contribute at most 49 after doubling.
    assert ((10-3)**2+12*((16+10-21)//2))//2 == 36
    print('vertex types', tested, 'quad maximum', 36)


def one_triple():
    # Enumerate all scalar data before the equality argument. P and Q
    # are sums of degree above five on B and on all doubles respectively.
    left = set()
    checked = 0
    for i in (0, 1):
        for a in range(6+i):
            z = 8-a
            for n, f in product(range(z*z//2+1), range(z*(2+i)+1)):
                m = n+2*f
                w = 4*a+m
                if w < 38+4*i:
                    continue
                for q in range((w-8-5*i)//3+1):
                    if 6*m > 120+4*q:
                        continue
                    for p in range(q+1):
                        checked += 1
                        if f+p > q+z*i or a*a+2*f+2*p > a+2*z+2*a*p:
                            continue
                        left.add((i, a, m, n, f, p, q))
                        assert w == 38+4*i
                        # There is room for at most one unit of deficit
                        # off the support. One would leave load <= 2,
                        # so a missed blank would demand at least two.
                        assert (5+2*i-(2*i))//3 == 1 and 5+2*i-(3+2*i) < 5
                        assert 45+i+q > 254-25*8
    assert left == {(0, 3, 26, 12, 7, 3, 10), (0, 4, 22, 8, 7, 3, 10),
                    (1, 4, 26, 8, 9, 4, 9)}
    print('one triple comparisons', checked, 'before equality', sorted(left))


def walk_bounds():
    # Test the scalar relaxations used in the proof separately from
    # the graph enumeration. Even odd internal masses are included.
    separate = joined = 0
    for a, b, i, j in product(range(7), range(7), range(2), range(2)):
        q = i+j
        for m in range(19):
            if 4*(a+b)+m >= 38+4*q:
                for c in range(min(a, b, q)+1):
                    z = 6+c-a-b
                    if z < 0:
                        continue
                    separate += 1
                    if c:
                        assert m > 12+2*z
                    elif m == 18:
                        assert 3*a > (6-a)*(2+i) or 3*b > (6-b)*(2+j)
                    else:
                        assert z == q == 0 and m > (6-a)*(2+i)+(6-b)*(2+j)
            w = 4*(a+b+2)+m
            if a+b > 4 or w < 38+4*q:
                continue
            joined += 1
            if a+b < 4 or q:
                assert m == 18 and 12+4*q+3*9 > w
            else:
                assert m >= 14 and w == 24+m
    # On the four touched doubles the lower bound on H is the sum
    # of the lower bounds on J and K. No integrality of N/2 is used.
    last = 0
    for n, e, f in product(range(3), range(5), range(9)):
        m = n+2*e+2*f
        if m < 14 or (n and f > 4) or (e and f > 6):
            continue
        last += 1
        assert 3*(max(4+2*e, f-2)+(f+1)//2) > 12+m
    assert min(separate, joined, last) > 0
    print('walk comparisons, separate, joined, four touched', separate, joined, last)


def graphs():
    pairs = list(combinations(range(6), 2))
    for mask in range(1 << len(pairs)):
        adj = [0]*6
        for k, (u, v) in enumerate(pairs):
            if mask >> k & 1:
                if adj[u] & adj[v]:
                    break
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        else:
            yield adj


def two_triples():
    # Fix the sides up to permutation of the six doubles. Test every
    # labeled graph on them. Neither the side inequalities nor the
    # four-side arithmetic from the manuscript is used in this test.
    count = separate = joined = assignments = 0
    pairs = list(combinations(range(6), 2))
    sides = []
    for a, b in product(range(7), repeat=2):
        for overlap in range(min(a, b)+1):
            if a+b-overlap <= 6:
                sides.append(((1 << a)-1, ((1 << b)-1) << (a-overlap)))
    for adj in graphs():
        count += 1
        mass = sum(row.bit_count() for row in adj)
        assert mass <= 18
        independent = [all(not (s >> v & 1 and row & s) for v, row in enumerate(adj))
                       for s in range(64)]
        for b, c in sides:
            if not independent[b] or not independent[c]:
                continue
            a = b.bit_count()+c.bit_count()
            common = (b & c).bit_count()
            for edge in (0, 1):
                if edge and (common or a > 4):
                    continue
                w = 4*(a+2*edge)+mass
                if w < 38:
                    continue
                for i, j in product(range(2), repeat=2):
                    if w < 38+4*(i+j) or common > i+j:
                        continue
                    rows = [d | (64 if b >> v & 1 else 0) | (128 if c >> v & 1 else 0)
                            for v, d in enumerate(adj)]
                    lo = [max(0, (r & (b | 128*edge)).bit_count()-i,
                              (r & (c | 64*edge)).bit_count()-j) for r in rows]
                    if not edge:
                        separate += 1
                        assert max(lo) > 2
                        continue
                    joined += 1
                    for q in product(*(range(k, 3) for k in lo)):
                        if 12+4*(i+j)+3*sum(q) > w:
                            continue
                        assignments += 1
                        assert any((rows[u] & rows[v]).bit_count() > q[u]+q[v]
                                   for u, v in pairs)
    assert count == 5789 and min(separate, joined, assignments) > 0
    print('two triples graphs', count, 'side pairs', len(sides), 'separate', separate,
          'joined', joined, 'degree assignments', assignments)


def current(e):
    for t, p, s in before(e):
        if e <= 128 and s == 39 and t == 5 and p != 20:
            continue
        if e == 127 and ((t >= 5 and s < 40) or (t == 6 and p > 20)):
            continue
        yield t, p, s


def census():
    removed = {127: {(5, 20, 39), (5, 21, 39), (6, 21, 42)}, 128: {(5, 21, 39)}}
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == removed.get(e, set())
        assert all(external_pass(v) for v in old-new)
        if e == 127:
            assert all(t <= 4 or s >= 40 for t, p, s in new)
            assert all(t != 6 or p <= 20 for t, p, s in new)
        if e == 128:
            assert (5, 20, 39) in new and (6, 21, 41) in new
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(old-new), 'still external', sorted(v for v in new if not external_pass(v)))
    assert source == [401, 389, 308, 201, 94] and sum(source) == 1393
    assert external == [400, 387, 306, 200, 94] and sum(external) == 1387
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    ledgers()
    one_triple()
    walk_bounds()
    two_triples()
    census()
