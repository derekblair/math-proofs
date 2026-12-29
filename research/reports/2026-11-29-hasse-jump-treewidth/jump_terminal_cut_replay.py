"""Minimum binary cut rank separating two terminal sets in a simple graph.

Each vertex v supplies two vectors, e_v and its adjacency column. Their
joint rank on a set S equals |S| plus the binary rank across its cut.
Contract the vectors of the required left vertices. Choose independent
representatives for as many free vertices as possible, one vector each.
An unsuccessful shortest-path search gives a minimizing left side.

Input sets and adjacency rows are integer bit masks on range(len(rows)).
None of the exported graph operations enumerates a powerset.
"""

from collections import Counter, deque
from itertools import combinations
from random import Random


def _indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def _reduce(pivots, vector):
    """Return residual and labels of the selected vectors used modulo terminals."""
    used = 0
    while vector:
        pivot = pivots.get(vector.bit_length())
        if pivot is None:
            break
        vector ^= pivot[0]
        used ^= pivot[1]
    return vector, used


def _insert(pivots, vector, label=0):
    rest, used = _reduce(pivots, vector)
    if rest:
        pivots[rest.bit_length()] = rest, used ^ label
    return bool(rest)


def exterior_basis(rows, mask):
    """Choose a basis of the columns outside mask restricted to mask."""
    pivots = {}
    selected = 0
    for i in _indices(((1 << len(rows))-1) ^ mask):
        if _insert(pivots, rows[i] & mask):
            selected |= 1 << i
    return selected


def _solve(rows, left, right, stats, certificate=None):
    full = (1 << len(rows))-1
    assert 0 <= left <= full and 0 <= right <= full and not left & right
    free = full ^ (left | right)
    fixed = {}
    for i in _indices(left):
        for tag, vector in enumerate((1 << i, rows[i])):
            if _insert(fixed, vector) and certificate is not None:
                certificate.append((i, tag))
    initial_rank = len(fixed) - left.bit_count()

    # Seed with independent unit vectors. Each label is a free vertex,
    # and all fixed vectors have label zero.
    pivots = fixed.copy()
    reps = {}
    for i in _indices(free):
        unit = 1 << i
        if _insert(pivots, unit, unit):
            reps[i] = unit

    while True:
        # An edge i -> j remembers which vector of i uses representative j.
        parent = {i: None for i in _indices(free) if i not in reps}
        pending = deque(parent)
        while pending:
            i = pending.popleft()
            for vector in (1 << i, rows[i]):
                rest, used = _reduce(pivots, vector)
                if rest:
                    break
                for j in _indices(used):
                    if j not in parent:
                        parent[j] = i, vector
                        pending.append(j)
            if rest:
                # The endpoint is independent of the old set. For the other
                # new vectors the path submatrix is triangular with diagonal
                # one, since a forward shortcut would shorten the path.
                length = 0
                while True:
                    reps[i] = vector
                    if parent[i] is None:
                        break
                    i, vector = parent[i]
                    length += 1
                if stats is not None:
                    stats['augmentations'] += 1
                    stats['longest exchange'] = max(stats['longest exchange'], length)
                break
        else:
            # Every unmatched vertex is reached. Modulo fixed vectors the
            # reached pairs span exactly the reached representatives. For
            # any other subset of free vertices, its chosen representatives
            # give a lower bound with at most the same number unmatched.
            reached = sum(1 << i for i in parent)
            if certificate is not None:
                certificate.extend((v, int(vector != 1 << v)) for v, vector in reps.items())
            return left | reached, initial_rank + len(reps) - free.bit_count()

        pivots = fixed.copy()
        for i, vector in reps.items():
            if not _insert(pivots, vector, 1 << i):
                raise AssertionError('Dependent representatives after exchange')


def minimum_cut(rows, left, right):
    """Return (mask, rank) minimizing cut rank with left in and right out."""
    return _solve(rows, left, right, None)


def certified_cut(rows, left, right):
    """Return the minimizing side, its two test sets and the independent owners."""
    proof = []
    side, rank = _solve(rows, left, right, None, proof)
    near = exterior_basis(rows, side)
    far = exterior_basis(rows, ((1 << len(rows))-1) ^ side)
    assert rank == near.bit_count() == far.bit_count()
    return side, near, far, tuple(proof)


def _brute_rank(rows, mask):
    # Enumerate the entire row space by symmetric differences, with no pivots.
    space = {0}
    for i in _indices(mask):
        row = rows[i] & ~mask
        space |= {x ^ row for x in space}
    assert len(space).bit_count() == 1
    return len(space).bit_length()-1


def _subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub-1) & mask


def _graph(n, edges):
    rows = [0]*n
    for i, j in edges:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return tuple(rows)


def _check(rows, stats, terminals):
    full = (1 << len(rows))-1
    ranks = [_brute_rank(rows, s) for s in range(full+1)]
    for s, r in enumerate(ranks):
        basis = exterior_basis(rows, s)
        assert not basis & s and basis.bit_count() == r == ranks[full ^ s]
        assert _brute_rank(tuple(x & basis for x in rows), s) == r
        stats['exterior bases'] += 1
    for left, right in terminals:
        s, r = _solve(rows, left, right, stats)
        assert left & s == left and not right & s and 0 <= s <= full
        assert r == ranks[s] == min(ranks[left | w] for w in _subsets(full ^ (left | right)))
        stats['terminal pairs'] += 1
        stats['strict improvements'] += r < min(ranks[left], ranks[right])
    stats['graphs'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    counts = Counter()
    for n in range(6):
        full = (1 << n)-1
        edges = tuple(combinations(range(n), 2))
        cases = [(a, b) for a in _subsets(full) for b in _subsets(full ^ a)]
        assert len(cases) == 3**n
        for mask in range(1 << len(edges)):
            _check(_graph(n, (edges[i] for i in _indices(mask))), counts, cases)
    print('all labelled simple graphs through five vertices', dict(sorted(counts.items())))
    rng = Random(19680)
    counts = Counter()
    for n in range(6, 13):
        for _ in range(8):
            edges = [e for e in combinations(range(n), 2) if rng.randrange(2)]
            cases = []
            for _ in range(96):
                a = rng.getrandbits(n)
                cases.append((a, rng.getrandbits(n) & ~a))
            _check(_graph(n, edges), counts, cases)
    assert counts['strict improvements']
    print('seeded graphs up to twelve vertices', dict(sorted(counts.items())))
    counts = Counter()
    for n in (8, 16, 32, 64, 128):
        rows = _graph(n, zip(range(n-1), range(1, n)))
        mask, rank = _solve(rows, 1, 1 << (n-1), counts)
        assert (mask, rank) == (1, 1) == minimum_cut(rows, 1, 1 << (n-1))
        assert counts['longest exchange'] == n-3
    print('paths through 128 vertices', dict(sorted(counts.items())))
