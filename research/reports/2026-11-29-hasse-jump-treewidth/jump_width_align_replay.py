"""Reconstruct path witnesses and pull marks back across load comparisons.

Keep position numbers separate from loads. Equal adjacent loads may
belong to bags with different vertices. Exercise both the seven-move
grid of BagProfileBlockTable and the overlapping cuts of BagProfileMark.
"""

from collections import Counter
from functools import cache
from itertools import groupby, product

from jump_width_loads_replay import below, grid_sums
from jump_width_profiles_replay import intervals, sums, typical


# The order of the choices is the order of Block.cell.
MOVES = ((1, 1, 1), (1, 1, 0), (1, 0, 1), (1, 0, 0),
         (0, 1, 1), (0, 1, 0), (0, 0, 1))


@cache
def solve(a, b, target):
    """Return a grid of real positions, or None. Use synchronous sweeps."""
    m, n, t = len(a), len(b), len(target)
    cells = [(i, j, k) for i, j, k in product(range(m), range(n), range(t))
             if a[i] + b[j] <= target[k]]
    # Omitted keys, including all mixed-empty states, return failure.
    old = {}
    for _ in range(m+n+t+1):
        table = {(m, n, t): ((), ())}
        for i, j, k in cells:
            for di, dj, dk in MOVES:
                rest = old.get((i+di, j+dj, k+dk))
                if rest is not None:
                    path, steps = rest
                    if di or dj:
                        path = ((i, j),) + path
                    table[i, j, k] = path, ((di, dj, dk),) + steps
                    break
        old = table
    return old.get((0, 0, 0))


def runs(word):
    return tuple(x for x, _ in groupby(word))


def words(alphabet, limit):
    return [w for n in range(limit+1) for w in product(range(alphabet), repeat=n)]


def check_grid():
    stats, moves = Counter(), Counter()
    for a, b in product(words(2, 3), repeat=2):
        # Two independent two-dimensional searches. Enumerate *all* real
        # sums, then compare each to the target by forward reachability.
        raw = grid_sums(a, b) if bool(a) == bool(b) else {}
        for c in words(3, 3):
            answer = solve(a, b, c)
            assert (answer is not None) == any(below(w, c) for w in raw)
            stats['triples'] += 1
            if answer is None:
                stats['rejections'] += 1
                continue
            path, steps = answer
            moves.update(steps)
            assert runs(i for i, _ in path) == tuple(range(len(a)))
            assert runs(j for _, j in path) == tuple(range(len(b)))
            assert len(path) <= len(a)+len(b) and runs(path) == path
            w = tuple(a[i]+b[j] for i, j in path)
            assert w in raw and below(w, c)
            stats['accepted'] += 1
    assert set(moves) == set(MOVES)
    print('binary inputs and ternary targets through length three', dict(stats))
    print('moves on accepting paths', [moves[m] for m in MOVES])


def paths(offset):
    """Two private vertices, each absent or present on one interval."""
    for n in range(1, 4):
        spans = [()] + [range(i, j) for i in range(n) for j in range(i+1, n+1)]
        for p, q in product(spans, repeat=2):
            yield tuple(1 | ((i in p) << offset) | ((i in q) << (offset+1))
                        for i in range(n))


def loads(bags):
    return tuple(b.bit_count()-1 for b in bags)


def connected(bags):
    return all(runs(bool(b & bit) for b in bags)
               in ((False,), (True,), (True, False), (False, True), (False, True, False))
               for bit in (1, 2, 4, 8, 16))


def check_bags():
    stats = Counter()
    for left, right in product(paths(1), paths(3)):
        assert all(x & y == 1 for x, y in product(left, right))
        a, b = loads(left), loads(right)
        targets = {typical(w) for w in sums(typical(a), typical(b), 4)}
        for target in sorted(targets):
            # Forget the sum path and solve from the reduced word alone.
            path, _ = solve(a, b, target)
            joined = tuple(left[i] | right[j] for i, j in path)
            assert all(z & 1 and z.bit_count() <= 1+max(target) for z in joined)
            assert below(loads(joined), target) and connected(joined)
            assert len(joined) <= len(left) + len(right)
            assert all(any(z & x == x for z in joined) for x in left + right)
            assert tuple(z & 7 for z in joined) == tuple(left[i] for i, _ in path)
            assert tuple(z & 25 for z in joined) == tuple(right[j] for _, j in path)
            stats['reconstructions'] += 1
            stats['shrunk input'] += (a, b) != (typical(a), typical(b))
        stats['bag pairs'] += 1

    # Checking the common mask only at the paired positions is insufficient.
    a, b = (3, 1, 1), (1, 1, 3)
    assert connected(a) and connected(b) and all(x & y == 1 for x, y in zip(a, b))
    assert not connected(tuple(x | y for x, y in zip(a, b)))
    print('union paths with two private vertices per side', dict(stats))


@cache
def cuts(w):
    if not w:
        return (((), ()),)
    return (((), w), (w[:1], w)) + tuple((w[:1]+l, r) for l, r in cuts(w[1:]))


def fits(k, l, m, r):
    return bool(m) and max(l+r, default=0) <= k and max(m) < k


@cache
def options(k, w):
    return tuple((l, m, r) for l, t in cuts(w) for m, r in cuts(t) if fits(k, l, m, r))


def dominates(small, large):
    return all(below(p, q) for p, q in zip(small, large))


def contacts(triples):
    return {(not l, not r) for l, _, r in triples}


def check_mark():
    stats = Counter()
    for w in words(2, 3):
        positions = tuple(range(len(w)))
        assert len(cuts(w)) == 2*len(w)+1
        # Brute force expands objects first, then chooses every nonempty
        # interval. Contract copies *within each piece*, retaining both cuts.
        split = set()
        for counts in product(range(1, 5), repeat=len(w)):
            indices = tuple(i for i, c in enumerate(counts) for _ in range(c))
            for i in range(len(indices)):
                for j in range(i+1, len(indices)+1):
                    parts = indices[:i], indices[i:j], indices[j:]
                    split.add(tuple(map(runs, parts)))
                    stats['expanded marks'] += 1
        marked = [(l, m, r) for l, t in cuts(positions) for m, r in cuts(t) if m]
        assert set(marked) == split
        for l, m, r in marked:
            assert runs(l+m+r) == positions and len(l+m+r) <= len(w)+2
        for k in range(3):
            own = options(k, w)
            assert len(own) <= (2*len(w)+1)**2
            brute = {tuple(tuple(w[i] for i in side) for side in p) for p in split}
            assert set(own) == {p for p in brute if fits(k, *p)}
            if w and max(w) <= k:
                assert set(own) == set(intervals(w, False, k-1))
            assert contacts(own) == contacts(options(k, typical(w)))
            stats['legal marks'] += len(own)
    for a, b in product(words(3, 3), repeat=2):
        if not below(a, b):
            continue
        for pair in cuts(b):
            assert any(dominates(p, pair) for p in cuts(a))
            stats['cut replacements'] += 1
        for k in range(4):
            small = options(k, a)
            large = options(k, b)
            assert contacts(large) <= contacts(small)
            for triple in large:
                assert any(dominates(p, triple) for p in small)
                stats['mark replacements'] += 1
    print('intervals with repetitions and componentwise replacements', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    check_grid()
    check_bags()
    check_mark()
