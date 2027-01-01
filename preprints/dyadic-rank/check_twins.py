"""Bounded checks for signed profiles using directed twins after diagonal edits."""
from collections import Counter
from itertools import product
from random import Random

from check_joint import literal
from check_overlay import emit
from check_pair import factor
from check_prune import masks, scan, verify
from check_rank_scale import scale
from check_segments import Schedule
from check_walk_tail import census


def augment(graph, diagonal):
    """Retain repetitions for the arc scan. Degrees count distinct neighbors."""
    raw = [list(row)+([i] if d else []) for i, (row, d) in
           enumerate(zip(graph, diagonal, strict=True))]
    out = list(map(set, raw))
    inc = [set() for _ in raw]
    for x, row in enumerate(raw):
        for y in row:
            inc[y].add(x)
    return raw, out, inc


def test_maps(data, left, right):
    raw, out, inc = data
    degree = all(len(out[x]) == len(out[left[x]]) and len(inc[x]) == len(inc[right[x]])
                 for x in range(len(raw)))
    arcs = all(y in out[left[x]] and right[y] in out[x]
               for x, row in enumerate(raw) for y in row)
    return degree, arcs


def transpose(rows, stats):
    """Increasing source order makes repeated hits consecutive in a bucket."""
    buckets = [[] for _ in rows]
    for x, row in enumerate(rows):
        for y in row:
            stats['visits'] += 1
            bucket = buckets[y]
            if not bucket or bucket[-1] != x:
                bucket.append(x)
                stats['writes'] += 1
    return buckets


def intern(signatures, stats):
    """Insert backwards, overwriting the terminal label even at a branch."""
    h = len(signatures).bit_length()
    trie, labels = [[None, None, None]], []

    def visit(row, insert):
        node = 0
        for y in row:
            assert 0 <= y < 1 << h
            for k in range(h):
                bit = (y >> k) & 1
                if trie[node][bit] is None:
                    assert insert
                    trie[node][bit] = len(trie)
                    trie.append([None, None, None])
                node = trie[node][bit]
                stats['insert' if insert else 'lookup'] += 1
        stats['terminals'] += 1
        return node

    for x in reversed(range(len(signatures))):
        trie[visit(signatures[x], True)][2] = x
    for row in signatures:
        node = visit(row, False)
        assert trie[node][2] is not None
        labels.append(trie[node][2])
    stats.update(nodes=len(trie),
                 prefixes=sum(z is not None and (a is not None or b is not None)
                              for a, b, z in trie))
    return labels


def automatic(data, stats):
    raw, out, inc = data
    n = len(raw)
    e, distinct = sum(map(len, raw)), sum(map(len, out))
    work = Counter()
    incoming = transpose(raw, work)
    outgoing = transpose(incoming, work)
    left, right = intern(outgoing, work), intern(incoming, work)
    assert work['visits'] == e+distinct and work['writes'] == 2*distinct
    h = n.bit_length()
    assert work['insert'] == work['lookup'] == 2*distinct*h <= 2*e*h
    assert work['nodes'] <= 2+work['insert'] and work['terminals'] == 4*n
    # Each pass visits the trie edges and constructs the bit strings once.
    fee = 2*(work['insert']+work['lookup'])+work['terminals']+2*n*(h+1)
    assert fee == 2*(2*(distinct*h+n)+2*distinct*h+n*(h+1))

    # Oracle only. Equal signatures must share the least original ID.
    for sets, rows, reps in ((out, outgoing, left), (inc, incoming, right)):
        first = {}
        for i, neighbors in enumerate(sets):
            assert rows[i] == sorted(neighbors)
            assert reps[i] == first.setdefault(frozenset(neighbors), i)
        assert len(set(reps)) == len(first)
    assert all(test_maps(data, left, right))
    stats.update(work)
    stats.update(hosts=1, raw_augmented=e, distinct=distinct, name_fee=fee)
    return left, right


def boundaries():
    """Stress long common prefixes, noisy unsorted lists and power-of-two widths."""
    stats = Counter()
    for n in sorted({2**k+i for k in range(1, 9) for i in (-1, 0, 1)}):
        graph = [[y for y in reversed(range(min(n, x % 11))) if y != x]*3
                 for x in range(n)]
        automatic(augment(graph, [x % 5 == 0 for x in range(n)]), stats)
    assert stats['prefixes'] and stats['distinct'] < stats['raw_augmented']
    return stats


def exhaustive():
    """Test every diagonal and every pair of maps through order three."""
    stats = Counter()
    for n in range(4):
        vertices = range(n)
        edges = [(x, y) for x in vertices for y in vertices if x != y]
        maps = list(product(vertices, repeat=n))
        for mask in range(1 << len(edges)):
            graph = [[] for _ in vertices]
            for k, (x, y) in enumerate(edges):
                if mask >> k & 1:
                    graph[x].extend([y]*(1+k % 3))
            for diagonal in product((False, True), repeat=n):
                data = augment(graph, diagonal)
                _, out, inc = data
                auto_left, auto_right = automatic(data, stats)
                rows, cols = len(set(auto_left)), len(set(auto_right))
                stats['augmented'] += 1
                for left, right in product(maps, repeat=2):
                    degree, arcs = test_maps(data, left, right)
                    valid = all(out[x] == out[left[x]] and inc[x] == inc[right[x]]
                                for x in vertices)
                    assert (degree and arcs) == valid
                    if valid:
                        assert rows <= len(set(left)) and cols <= len(set(right))
                    stats.update(trials=1, accepted=valid, rejected=not valid,
                                 degree_only=degree and not arcs, arcs_only=arcs and not degree)
    assert stats['degree_only'] and stats['arcs_only']
    return stats


def collect(terms):
    tree = 0
    for term in reversed(terms):
        tree = ('add', tree, term)
    return tree


def inject(rows):
    """Subtract each collision of the first role with an injective tail."""
    if not rows:
        return 1
    first, *tail = rows
    free = ('mul', collect(first), inject(tail))
    collisions = []
    for i, row in enumerate(tail):
        merged = [('mul', x, y) for x, y in zip(first, row, strict=True)]
        collisions.append(inject(tail[:i]+[merged]+tail[i+1:]))
    return 'add', free, ('mul', collect(collisions), -1)


class TwinSchedule(Schedule):
    """Reuse one reverse stack across all pairs, with one adjoint per input."""
    def __init__(self, data, left, right, p, stats):
        assert all(test_maps(data, left, right))
        _, out, inc = data
        n, h = len(out), p+2
        self.base, self.scratch = n*h, 3*h+1
        self.segments = []
        capacity = (n+1)*factor(h, 2)
        for i, j in product(sorted(set(left)), sorted(set(right))):
            masks = [{x for x in range(n) if left[x] == i},
                     {y for y in range(n) if right[y] == j}] + [out[i] & inc[j]]*p
            rows = [[(k*n+a,) if a in mask else 0 for a in range(n)]
                    for k, mask in enumerate(masks)]
            code = list(emit(inject(rows), self.base))
            peak = max(slot-self.base for _, slot, _, _ in code)
            assert peak <= 3*h and len(code) <= capacity
            stats['peak_offset'] = max(stats['peak_offset'], peak)
            self.segments.append(code)
        self.instructions = sum(map(len, self.segments))
        self.frames = [None]*max(map(len, self.segments), default=0)
        self.width = capacity.bit_length()
        assert len(self.segments) == len(set(left))*len(set(right))
        stats.update(jobs=len(self.segments), emitted=self.instructions,
                     bound=len(self.segments)*capacity)


def cases():
    """Supply a certificate separately from the raw graph."""
    for n, p in ((0, 3), (1, 3), (5, 3), (6, 4)):
        full = [[y for y in range(n) if x != y] for x in range(n)]
        yield full, [True]*n, [0]*n, [n-1]*n, p
    # Two dense shores. Do not add loops within either independent side.
    shores = [x//4 for x in range(8)]
    bipartite = [[y for y in range(8) if shores[x] != shores[y]] for x in range(8)]
    yield bipartite, [False]*8, [4*s for s in shores], [4*s+3 for s in shores], 3
    # Row and column classes cross. The diagonal varies within a row class.
    dense = [[y for y in reversed(range(8)) if x != y and (x < 4 or y % 2)]
             for x in range(8)]
    diagonal = [x < 4 or x % 2 == 1 for x in range(8)]
    yield dense, diagonal, [4*s for s in shores], [x % 2 for x in range(8)], 3
    yield [row*3 for row in dense], diagonal, [4*s+2 for s in shores], [6, 7]*4, 3
    # Valid maps need not fix every point in their images.
    yield [[1, 2], [2, 0], [0, 1]], [True]*3, [1, 0, 1], [0, 2, 1], 0
    yield [[1, 1], [2], [3], []], [False]*4, range(4), range(4), 1
    yield [[] for _ in range(5)], [False]*5, [0]*5, [3]*5, 3


def compare(plan, weights, primes, total, exact, stats):
    n = len(weights[0])
    z, values = plan.run(weights)
    assert z == total and len(values) == n*len(weights)
    assert all(v == exact[key] for key, v in values.items())
    assert all(sum(values[j, x] for x in range(n)) == total for j in range(len(weights)))
    for q in primes:
        z, residues = plan.run(weights, q, stats=stats)
        assert z == total % q and residues == {k: v % q for k, v in values.items()}
    return values


def signed():
    stats = Counter()
    rng = Random(18280)
    for graph, diagonal, left, right, p in cases():
        n, h = len(graph), p+2
        plan = TwinSchedule(augment(graph, diagonal), left, right, p, stats)
        # Compare the two volume tests at r=1, without assuming any cut ranks.
        e, _, walks, _ = census(graph)
        volume = (n+1)*len(plan.segments)
        if p >= 3:
            threshold = 2*e+n*scale(1, p)
            stats.update(tests=1, walk_pass=walks <= threshold, twin_pass=volume <= threshold,
                         twin_only=volume <= threshold < walks,
                         walk_only=walks <= threshold < volume)
            print('order, arity, raw, walks, volume, threshold', n, p, e, walks, volume, threshold)
        weights = [[rng.randrange(-4, 5) for _ in graph] for _ in range(h)]
        if n:
            weights[0][0] = 0
            weights[1][-1] = -(2**65+3)
        total, exact = literal(graph, range(n), weights)
        values = compare(plan, weights, (2, 3, 17), total, exact, stats)
        stats.update(profiles=1, entries=n*h, sums=h,
                     negative=sum(v < 0 for v in values.values()),
                     positive=sum(v > 0 for v in values.values()))
    assert stats['positive'] and stats['negative'] and stats['twin_only'] and stats['walk_only']
    assert stats['pushes'] == stats['pops'] == 3*stats['emitted']
    return stats


def selection_cases():
    for graph, diagonal, _, _, p in cases():
        if p != 3:
            continue
        n = len(graph)
        dense = [[(1, -2, 3)[(x+i*i) % 3] for x in range(n)] for i in range(p+2)]
        disjoint = [[v if (x == i if i < 2 else x >= 2) else 0
                     for x, v in enumerate(row)] for i, row in enumerate(dense)]
        for weights in (dense, disjoint):
            yield graph, diagonal, weights, None
        if n == 5 and all(diagonal):
            # Suppress the loops but retain the one-pair proposal. Its volume
            # wins the comparison, so the certificate must force the fallback.
            bad = [0]*n
            yield graph, [False]*n, dense, (bad, range(n))
            yield graph, [False]*n, dense, (range(n), bad)
            yield graph, [False]*n, dense, (bad, bad)
            yield graph, [False]*n, dense, None
    # A nonempty tie with six contributing assignments. The three middle
    # roles must cover {2,3,4}, so the sink can only take vertex 1.
    graph = [[y for y in range(6) if y != x] for x in range(6)]
    supports = [{0}, {1, 2}] + [{2, 3, 4}]*3
    yield graph, [True]*6, [[int(x in s) for x in range(6)] for s in supports], None


def combined():
    """Choose before compilation. Check the chosen output on the original host."""
    stats = Counter()
    for graph, diagonal, weights, supplied in selection_cases():
        n, p = len(graph), len(weights)-2
        data = augment(graph, diagonal)
        left, right = supplied if supplied else automatic(data, Counter())
        valid = all(test_maps(data, left, right))
        assert valid == (supplied is None)
        kept, _ = scan(graph, masks(graph, weights))
        _, _, walks, degrees = census(kept)
        score = sum(a*b for a, b in degrees)
        volume = (n+1)*len(set(left))*len(set(right))
        assert score == walks <= census(graph)[2]
        if not valid:
            assert volume < score
        total, exact = literal(graph, range(n), weights)
        local = Counter()
        if valid and volume <= score:
            plan = TwinSchedule(data, left, right, p, local)
            compare(plan, weights, (2, 17, 257, 65537), total, exact, local)
            route, score = 'twin', volume
        else:
            verify(kept, weights, range(n), (total, exact), local)
            route = 'pruned' if valid else 'fallback'
        assert score == (min(volume, walks) if valid else walks)
        if volume == walks and valid:
            assert route == 'twin'
            stats['nonzero_ties'] += bool(total)
        assert all(sum(exact[j, x] for x in range(n)) == total for j in range(p+2))
        stats[route] += 1
        stats[route+'_nonzero'] += bool(total)
        stats.update(entries=n*(p+2), sums=p+2, sweeps=local['sweeps'], ties=volume == walks)
    assert stats['nonzero_ties']
    assert all(stats[route+'_nonzero'] for route in ('twin', 'pruned', 'fallback'))
    return stats


def joint():
    """Build both partitions and execute a single chosen solver."""
    stats = Counter()
    rows = [(g, w) for g, _, w, supplied in selection_cases() if supplied is None]
    g = [[y for y in range(8) if x//2 != y//2] for x in range(8)]
    rows.append((g, [[1]*8 for _ in range(5)]))
    for graph, weights in rows:
        n, p = len(graph), len(weights)-2
        options = []
        for d in (False, True):
            data = augment(graph, [d]*n)
            left, right = automatic(data, Counter())
            options.append(((n+1)*len(set(left))*len(set(right)), data, left, right))
        closed = options[1][0] <= options[0][0]
        volume, data, left, right = options[closed]
        kept, _ = scan(graph, masks(graph, weights))
        walks = census(kept)[2]
        e, _, orig, _ = census(graph)
        score = min(volume, walks)
        assert score == min(walks, options[0][0], options[1][0])
        assert score <= orig
        allowance = 2*e+n
        total, exact = literal(graph, range(n), weights)
        run = Counter()
        if volume <= walks:
            plan = TwinSchedule(data, left, right, p, run)
            compare(plan, weights, (2, 17, 257, 65537), total, exact, run)
            stats['closed' if closed else 'open'] += 1
        else:
            verify(kept, weights, range(n), (total, exact), run)
            stats['walk'] += 1
        stats.update(cases=1, entries=n*(p+2), sums=p+2, sweeps=run['sweeps'],
                     improved=score <= allowance < orig, above=score > allowance)
    assert all(stats[k] for k in ('open', 'closed', 'walk', 'above', 'improved'))
    return stats


def paired():
    """The diagonal at a vertex cannot change its missing partner."""
    stats = Counter()
    for n in (8, 16, 32, 64, 128):
        g = [[y for y in range(n) if x//2 != y//2] for x in range(n)]
        weights = [[1]*n for _ in range(5)]
        assert scan(g, masks(g, weights))[0] == g
        e, _, walks, _ = census(g)
        assert e == n*(n-2) and walks == n*(n-2)**2
        for d in (False, True):
            left, right = automatic(augment(g, [d]*n), Counter())
            assert len(set(left)) == len(set(right)) == (n if d else n//2)
        score = min(walks, (n+1)*(n//2)**2)
        assert score > 2*e+n
        stats[n] = score-(2*e+n)
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('map certificates', dict(exhaustive()))
    print('sparse boundaries', dict(boundaries()))
    print('signed profiles', dict(signed()))
    print('selection', dict(combined()))
    print('joint selection', dict(joint()))
    print('paired excess', dict(paired()))
