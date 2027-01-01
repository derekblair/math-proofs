"""Capped terminal completions, side counts and exact palette trials.

Each bit mask is a set of vertex names. The exchange algorithm answers
terminal queries. Independent row elimination on complete cuts checks
the projection invariant. Count complementary sides separately.
"""

from collections import Counter
from functools import cache
from itertools import product

from jump_assembly_replay import target
from jump_exterior_search_replay import restricted
from jump_exterior_span_replay import optimum
from jump_local_supports_replay import supports
from jump_probe_certificate_replay import dimension, vertices
from jump_probe_table_replay import graph
from jump_profiles_replay import covers, orders, shortest
from jump_terminal_cut_replay import exterior_basis, minimum_cut
from jump_two_replay import read


def mask(xs):
    return sum(1 << x for x in xs)


def rank(rows, side):
    return dimension(rows[x] & ~side for x in vertices(side))


def scanner(rows, stats):
    full = (1 << len(rows)) - 1

    @cache
    def minimum(t, w):
        assert w & t == w
        side, j = minimum_cut(rows, w, t ^ w)
        assert side & t == w and rank(rows, side) == j
        stats['distinct terminal minima'] += 1
        return j

    def complete(t, w, j, cap, expected):
        """Check each level before imposing the cap. Fail closed on overflow."""
        assert cap > 0
        live = [w] if minimum(t, w) <= j else []
        assert set(live) == {s & t for s in expected}
        stats['scans'] += 1
        stats['infeasible seeds'] += not live
        for x in vertices(full ^ t):
            t |= 1 << x
            candidates = live + [a | (1 << x) for a in live]
            live = [a for a in candidates if minimum(t, a) <= j]
            assert len(live) == len(set(live))
            assert set(live) == {s & t for s in expected}
            assert len(live) <= len(expected)
            stats['branch levels'] += 1
            if len(live) > cap:
                # Subsequent steps on the empty list preserve it.
                stats['overflows'] += 1
                stats['early overflows'] += t != full
                live = []
                break
        assert set(live) == (expected if len(expected) <= cap else set())
        return live

    def double(j, expected):
        assert 0 in expected
        for i in range(len(rows)+1):
            cap = 1 << i
            hits = complete(0, 0, j, cap, expected)
            if hits:
                assert len(expected) <= cap < 2*len(expected)
                stats['completed directories'] += 1
                stats['doublings'] += i
                return {frozenset(vertices(a)) for a in hits}
        raise AssertionError('No successful capacity')

    return complete, double


def check_sides(rows, stats):
    """Every crossing edge must lie in the two-step zone of a basis."""
    n = len(rows)
    full = (1 << n)-1
    degree = max(map(int.bit_count, rows), default=0)
    vicinity = list(rows)
    for x in range(n):
        for y in vertices(rows[x]):
            vicinity[x] |= rows[y]
    radius = max(map(int.bit_count, vicinity), default=0)
    assert radius <= degree*(degree+1)
    reached = 1 if n else 0
    for _ in range(n):
        for x in vertices(reached):
            reached |= rows[x]
    connected = reached == full
    stats['graphs'] += 1
    stats['connected'] += connected
    keys, ranks = {}, {}
    for side in range(full+1):
        j = ranks[side] = rank(rows, side)
        basis = exterior_basis(rows, side)
        assert not basis & side and basis.bit_count() == j
        zone = 0
        for z in vertices(basis):
            zone |= vicinity[z]
        assert zone.bit_count() <= j*radius
        for x in vertices(side):
            if rows[x] & ~side:
                assert rows[x] & basis
                assert (1 << x) & zone and not rows[x] & ~side & ~zone
                stats['nonzero rows'] += 1
        if connected:
            # The extra bit at vertex zero fixes the choice of side.
            key = basis, side & (zone | 1)
            assert keys.setdefault(key, side) == side
            stats['unique encodings'] += 1
    stats['sides'] += len(ranks)
    for j in range(n//2+1):
        count = sum(r <= j for r in ranks.values())
        assert all(ranks[full ^ s] == r for s, r in ranks.items())
        if connected:
            assert count <= (n+1)**j * 2**(j*radius+1)
    return ranks


def exhaustive():
    stats = Counter()
    for n in range(6):
        # All naturally numbered strict orders. Keep coincident covers
        # as separate tests when the original orders differ.
        for relation in orders(n):
            rows = graph(n, covers(n, relation))
            ranks = check_sides(rows, stats)
            complete, double = scanner(rows, stats)
            for j in range(n//2+1):
                valid = {a for a, r in ranks.items() if r <= j}
                double(j, valid)
                for split in product(range(3), repeat=n):
                    t = mask(i for i, s in enumerate(split) if s)
                    w = mask(i for i, s in enumerate(split) if s == 2)
                    expected = {a for a in valid if a & t == w}
                    stats['terminal cases'] += 1
                    for cap in {1, max(1, len(expected)-1), max(1, len(expected))}:
                        complete(t, w, j, cap, expected)
    assert stats['graphs'] == 408
    assert stats['early overflows'] and stats['infeasible seeds']
    return stats


def families(n):
    m = n//2
    assert n == 2*m and n >= 6
    yield 'path', frozenset((i, i+1) for i in range(n-1))
    yield 'pairs', frozenset((i, m+i) for i in range(m))
    yield 'half', frozenset((i, m+j) for i in range(m) for j in range(i, m))
    yield 'cycle', frozenset((i, j) for i in range(0, n, 2) for j in ((i-1) % n, (i+1) % n))


def palettes():
    stats = Counter()
    for n in range(5):
        for relation in orders(n):
            arcs = covers(n, relation)
            rows = graph(n, arcs)
            _, double = scanner(rows, stats)
            for d in (False, True):
                g = target(arcs, d)
                for j in range(n+2):
                    guide = double(j, {a for a in range(1 << n) if rank(rows, a) <= j})
                    length = restricted(n, j, d, g, guide)
                    ref = shortest(n, j, d, g)
                    assert length == (len(ref) if ref else None)
                    stats['length trials'] += 1
                    if ref:
                        assert set(supports(ref)) <= guide
                        stats['shortest minima'] += 1
                        break
                else:
                    raise AssertionError('Missing minimum')
    for n in (6, 8):
        for name, arcs in families(n):
            rows = graph(n, arcs)
            ranks = check_sides(rows, stats)
            _, double = scanner(rows, stats)
            full = {frozenset(vertices(a)) for a in ranks}
            for d in (False, True):
                g = target(arcs, d)
                k = optimum(n, g, full)
                for j in range(k+1):
                    guide = double(j, {a for a, r in ranks.items() if r <= j})
                    # Use the partition oracle as a threshold test only.
                    # Every size-based fallback it can use for a yes
                    # answer has at most j vertices. All subsets of that
                    # support occur, so a parse with distinct colours exists.
                    assert all(s in guide for s in full if len(s) <= j)
                    assert (optimum(n, g, guide) <= j) == (j == k)
                    stats['partition trials'] += 1
                stats['larger minima'] += 1
                stats['proper guide at minimum'] += len(guide) < len(full)
                if name == 'cycle' and n == 8:
                    assert k == 4
    assert stats['shortest minima'] == 102 and stats['proper guide at minimum']
    return stats


def counts():
    stats = Counter()
    for n in (8, 12, 16):
        for name, arcs in families(n):
            ranks = check_sides(graph(n, arcs), stats)
            mass = tuple(sum(r <= j for r in ranks.values()) for j in range(5))
            if name == 'path':
                assert mass[1] == 4*n - 4
            if name == 'pairs':
                assert mass[0] == 1 << (n//2)
            print(name, n, 'sides through rank 0, 1, 2, 3, 4', mass)
    return stats


def path_hints():
    """Recover every support of a three-colour path using at most four names."""
    stats = Counter()
    for n in (4, 8, 16, 32, 64):
        arcs = frozenset((i, i+1) for i in range(n-1))
        rows = graph(n, arcs)
        complete, _ = scanner(rows, stats)
        tape = [(1, 1, 0)]
        for i in range(1, n):
            tape.extend([(1, 2, i), (2, 0, 0), (4, 1, 2), (3, 1, 0), (3, 2, 1)])
        for d in (False, True):
            read(tape, n, 3, d, target(arcs, d))
            stats['tapes'] += 1
        needed = set(supports(tape))
        assert len(needed) == 2*n-1
        for s in needed:
            a = mask(s)
            if len(s) == n:
                t, j = 1, 0
            elif len(s) == 1:
                x, = s
                start = max(0, min(x-1, n-3))
                t, j = 7 << start, 1
            else:
                assert s == frozenset(range(len(s)))
                start = min(len(s)-2, n-4)
                t, j = 15 << start, 1
            assert t.bit_count() <= 4 and j == rank(rows, a)
            assert complete(t, t & a, j, 1, {a}) == [a]
            stats['unique completions'] += 1
            stats['unspecified names'] += n-t.bit_count()
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for suite in (exhaustive, palettes, counts, path_hints):
        print(suite.__name__, dict(sorted(suite().items())))
