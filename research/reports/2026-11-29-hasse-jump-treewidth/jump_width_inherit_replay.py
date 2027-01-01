"""Width search with unfiltered inherited bags and fixed-terminal cuts.

The generator never tests potential maximal cliques. Each old bag has
just one heir before the size cutoff. Independent subset tests check
coverage at every prefix, including when incompatible rows survive.
"""

from collections import Counter
from functools import cache
from itertools import combinations

from jump_width_completion_replay import accepts, exact_width, measure
from jump_width_detour_replay import candidate, minimal, residual
from jump_width_holes_replay import adjacency, components, literal, neighbourhood
from jump_width_profiles_replay import bits, subsets


def small(vertices, k):
    for r in range(min(k, vertices.bit_count())+1):
        for members in combinations(bits(vertices), r):
            yield sum(members)


def layers(adj, vertices, target, deleted, limit):
    """For each possible source, find one shortest path of at most limit interiors."""
    row = {x: 0 for x in bits(vertices) if adj[x] & target}
    for _ in range(limit):
        new = dict(row)
        for x in bits(vertices):
            if x not in row:
                for y in bits(adj[x] & vertices & ~deleted):
                    if y in row:
                        assert not y & row[y]
                        new[x] = y | row[y]
                        break
        if len(new) == len(row):
            break
        row = new
    return row


def fixed(adj, vertices, k, h, stats):
    """Filter bounded-search leaves for the original two terminals only."""
    limit = 2*h-1
    full = vertices.bit_count()

    @cache
    def probe(target, deleted, depth):
        return layers(adj, vertices, target, deleted, depth)

    for s, t in combinations(bits(vertices), 2):
        stack, cuts = [(0, k)], set()
        visits = 0
        while stack:
            deleted, room = stack.pop()
            visits += 1
            path = probe(t, deleted, limit).get(s)
            if path is None:
                # True disconnection uses the full depth. The one-at-a-time
                # restorations must each succeed at the short depth.
                if s in probe(t, deleted, full):
                    stats['long residuals'] += 1
                elif all(s in probe(t, deleted ^ v, limit) for v in bits(deleted)):
                    cuts.add(deleted)
                else:
                    stats['failed restorations'] += 1
            elif room:
                assert not path & (deleted | s | t) and path.bit_count() <= limit
                stack.extend((deleted | v, room-1) for v in bits(path))
        assert visits <= (k+1)*limit**k and len(cuts) <= limit**k
        stats['terminal pairs'] += 1
        stats['search visits'] += visits
        yield s, t, cuts
    probe.cache_clear()


def exact_fixed(adj, vertices, s, t, k, h):
    """Brute force every possible deletion, checking distances by forward BFS."""
    want = set()
    for cut in small(vertices ^ s ^ t, k):
        live = vertices ^ cut
        if residual(adj, live, s, t) is not None:
            continue
        for v in bits(cut):
            path = residual(adj, live | v, s, t)
            if path is None or path.bit_count() > 2*h-1:
                break
        else:
            want.add(cut)
    return want


def heir(adj, old, v, bag):
    """Reach from v through old vertices outside the bag. Stop upon entering it."""
    seen = adj[v] & old
    pending = seen & ~bag
    while pending:
        x = pending & -pending
        fresh = adj[x] & old & ~seen
        seen |= fresh
        pending = (pending ^ x) | (fresh & ~bag)
    return bag if bag & ~seen else bag | v


def inherit(adj, k, h, stats):
    old, prev, bags = 0, set(), {0}
    for v in adj:
        live = old | v
        cuts = set()
        for s, t, kept in fixed(adj, live, k, h, stats):
            assert kept == exact_fixed(adj, live, s, t, k, h)
            cuts.update(kept)
        assert cuts == {c for c in small(live, k) if minimal(adj, live, c)}
        current = set()
        for bag in bags:
            b = heir(adj, old, v, bag)
            stats['augmented' if b != bag else 'unchanged'] += 1
            current.add(b)
        for cut in cuts:
            current.add(cut | v)
            current.update(cut | t for t in prev)
        assert len(current) <= len(bags) + len(cuts)*(1+len(prev))
        bags = {b for b in current if b.bit_count() <= k+1}
        want = {b for b in small(live, k+1) if candidate(adj, live, b)}
        assert want <= bags, (adj, live, k, want - bags)
        stats['prefixes'] += 1
        stats['pmcs'] += len(want)
        stats['extra bags'] += len(bags - want)
        stats['padded prefixes'] += bool(bags - want)
        old, prev = live, cuts
    return bags


def tape(adj, bags):
    """Choose from all subsets of supplied rows, validating child jobs recursively."""
    allowed = {0}
    for b in bags:
        allowed.update(subsets(b, 0))

    @cache
    def job(remaining, boundary):
        row = tuple(v.bit_length()-1 for v in bits(boundary))
        if not remaining:
            return ((True, row),)
        part = min(components(adj, remaining), key=int.bit_length)
        contacts = neighbourhood(adj, part)
        assert not contacts & ~boundary
        for x in bits(part):
            child = contacts | x
            if child not in allowed:
                continue
            left = job(part ^ x, child)
            if left is not None:
                right = job(remaining ^ part, boundary)
                if right is not None:
                    return left + right + ((False, row),)
        return None

    out = job((1 << len(adj))-1, 0)
    job.cache_clear()
    return out


def compatible(n, edges, bags, k):
    """A single width-k tree can contain all bags iff their union of cliques fits."""
    filled = set(edges)
    for bag in bags:
        filled.update(combinations((i for i in range(n) if bag >> i & 1), 2))
    return accepts(frozenset(range(n)), frozenset(filled), k)


def check(n, edges, budgets, stats):
    adj = adjacency(n, edges)
    live = (1 << n)-1
    h = literal(adj)
    width = exact_width(n, edges) if n <= 5 else next(
        k for k in range(n+1) if accepts(frozenset(range(n)), frozenset(edges), k))
    for k in budgets:
        bags = inherit(adj, k, h, stats)
        result = tape(adj, bags)
        assert (result is not None) == (width <= k)
        extra = {b for b in bags if not candidate(adj, live, b)}
        stats['trials'] += 1
        stats['padded trials'] += bool(extra)
        if result is None:
            stats['rejections'] += 1
            stats['padded rejections'] += bool(extra)
        else:
            actual = measure(n, edges, result)
            assert width <= actual <= k
            stats['optimal tapes'] += actual == width
            stats['padded at optimum'] += bool(extra) and k == width
            if n <= 5 and k == width and not compatible(n, edges, bags, k):
                stats['incompatible at optimum'] += 1
                stats['extras break compatibility'] += compatible(n, edges, bags-extra, k)
            used = {sum(1 << i for i in row) for _, row in result}
            stats['extra nonempty rows used'] += len((used & extra) - {0})


def main():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            check(n, edges, range(n+1), stats)
    assert stats['extras break compatibility']
    assert stats['padded rejections'] and stats['padded at optimum']
    assert stats['extra nonempty rows used'] and stats['failed restorations']
    print('all graphs through five, all budgets', dict(sorted(stats.items())))

    stats = Counter()
    for n in (10, 12, 14):
        edges = [(i, i+1) for i in range(n-1)]
        if n > 10:
            edges.extend((i, i+3) for i in range(0, n-3, 2))
        check(n, edges, (1, 2, 3), stats)
    assert stats['long residuals']
    print('long strips', dict(sorted(stats.items())))

    # Forcing the path limit too low loses the separator selecting
    # one internal vertex from each of the two long branches.
    adj = adjacency(16, [(i, (i+1) % 16) for i in range(16)])
    live = (1 << 16)-1
    stats = Counter()
    for h, expected in ((3, 0), (4, 49), (16, 49)):
        cuts = next(c for s, t, c in fixed(adj, live, 2, h, stats) if (s, t) == (1, 256))
        assert cuts == exact_fixed(adj, live, 1, 256, 2, h)
        assert len(cuts) == expected
    print('opposite terminals on a 16-cycle at limits 5, 7 and 31', [0, 49, 49])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
