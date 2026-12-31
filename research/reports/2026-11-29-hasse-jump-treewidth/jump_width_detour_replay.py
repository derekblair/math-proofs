"""Small separators and candidate bags on induced prefixes.

Implement the four Bouchitté–Todinca cases with size limits at every
prefix. The path search needs an upper bound h on induced cycle length.
The joint replay measures h on a guide, without a chordality promise.
"""

from collections import Counter, deque
from itertools import combinations

from jump_width_holes_replay import adjacency, components, cycle_bound, literal, neighbourhood
from jump_width_profiles_replay import bits


def residual(adj, live, a, b):
    """Internal vertices of one shortest path, None if disconnected."""
    parent = {a: 0}
    todo = deque([a])
    unseen = live ^ a
    while todo:
        u = todo.popleft()
        if adj[u] & b:
            path = 0
            while u != a:
                path |= u
                u = parent[u]
            return path
        for v in bits(adj[u] & unseen):
            parent[v] = u
            unseen ^= v
            todo.append(v)
    return None


def shores(adj, vertices, cut):
    return [neighbourhood(adj, d) & vertices for d in components(adj, vertices ^ cut)]


def minimal(adj, vertices, s):
    return shores(adj, vertices, s).count(s) >= 2


def separators(adj, vertices, k, h, stats):
    """All minimal separators of size at most k, including empty when appropriate."""
    answers = set()
    for a, b in combinations(bits(vertices), 2):
        if adj[a] & b:
            continue
        pending, seen = [0], {0}
        while pending:
            deleted = pending.pop()
            stats['path searches'] += 1
            path = residual(adj, vertices ^ deleted, a, b)
            if path is None:
                if deleted not in answers and minimal(adj, vertices, deleted):
                    answers.add(deleted)
            elif path.bit_count() >= 2*h:
                stats['long skips'] += 1
            elif deleted.bit_count() < k:
                for v in bits(path):
                    if deleted | v not in seen:
                        seen.add(deleted | v)
                        pending.append(deleted | v)
    return answers


def candidate(adj, vertices, bag):
    """No full component and every pair linked outside the other bag vertices."""
    contacts = shores(adj, vertices, bag)
    if bag in contacts:
        return False
    for v in bits(bag):
        reached = adj[v] | v
        for s in contacts:
            if s & v:
                reached |= s
        if bag & ~reached:
            return False
    return True


def directory(adj, k, h, stats):
    """Stream prefix directories. S and T come from different prefixes."""
    vertices, prev, old = 0, set(), {0}
    for v in adj:
        vertices |= v
        cuts = separators(adj, vertices, k, h, stats)
        fresh = set()

        def add(bag, case):
            if (bag not in fresh and bag.bit_count() <= k+1
                    and candidate(adj, vertices, bag)):
                fresh.add(bag)
                stats[case] += 1

        for bag in old:
            add(bag, 'unchanged')
            add(bag | v, 'augmented')
        for s in cuts:
            add(s | v, 'one separator')
            for t in prev:
                add(s | t, 'two separators')
        assert len(fresh) <= len(old) + len(cuts)*(1 + len(prev))
        stats['cuts'] += len(cuts)
        stats['peak bags'] = max(stats['peak bags'], len(fresh))
        yield vertices, cuts, fresh
        old, prev = fresh, cuts


def check(adj, k, h, stats):
    for vertices, cuts, bags in directory(adj, k, h, stats):
        # Vertices are numbered in prefix order here.
        assert vertices & (vertices+1) == 0
        want = {s for s in range(vertices+1)
                if s.bit_count() <= k and minimal(adj, vertices, s)}
        assert cuts == want, (adj, vertices, k, cuts ^ want)
        want = {b for b in range(vertices+1)
                if b.bit_count() <= k+1 and candidate(adj, vertices, b)}
        assert bags == want, (adj, vertices, k, bags ^ want)
        stats['prefix checks'] += 1


def main():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            adj = adjacency(n, [e for i, e in enumerate(pairs) if code >> i & 1])
            for k in range(n+1):
                check(adj, k, literal(adj), stats)
                stats['trials'] += 1
    assert stats['two separators']
    print('graphs through five, all cutoffs, every prefix', dict(sorted(stats.items())))

    # Even with h=4 the length cap can reject some pairs. The full shore
    # argument guarantees *some* choice of terminals for every small cut.
    stats = Counter()
    for n in (10, 12, 14):
        edges = [(i, i+1) for i in range(n-1)]
        if n > 10:
            edges.extend((i, i+3) for i in range(0, n-3, 2))
        adj = adjacency(n, edges)
        check(adj, 3, literal(adj), stats)
    assert stats['long skips']
    print('long strips, every prefix', dict(sorted(stats.items())))

    # A separator with one arbitrary choice per strand. An artificially
    # small h can miss answers, so the measured cap matters.
    stats = Counter()
    for r, length in ((2, 9), (3, 10), (4, 5)):
        edges = []
        for i in range(r):
            path = [0] + list(range(2+i*(length-1), 2+(i+1)*(length-1))) + [1]
            edges.extend(zip(path, path[1:]))
        n = 2 + r*(length-1)
        adj = adjacency(n, edges)
        from jump_width_guide_replay import guide
        h = cycle_bound(adj, guide(n, edges, 2), stats)
        assert h == 2*length
        live = (1 << n)-1
        correct = separators(adj, live, r, h, stats)
        assert sum(not s & 3 and residual(adj, live ^ s, 1, 2) is None
                   for s in correct) == (length-1)**r
        low = separators(adj, live, r, 3, stats)
        stats['missed at three'] += len(correct - low)
        print('strands / length / minimal separators / too-small cap',
              r, length, len(correct), len(low))
    assert stats['missed at three']
    print('parallel paths', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
