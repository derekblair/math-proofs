"""Exact width and jump recovery using small prefix separators.

Search on the original graph using an independently measured induced
cycle bound. The dictionary contains possible boundaries, not a bag
family known to realize a decomposition. Only selected pivots are used
in the tape. Literal width and list optima occur only in the tests.
"""

from collections import Counter
from itertools import combinations
from random import Random

from jump_joint_replay import extensions, on_tape
from jump_profiles_replay import covers, orders, rename
from jump_width_completion_replay import exact_width, measure
from jump_width_detour_replay import directory
from jump_width_guide_replay import guide
from jump_width_holes_replay import adjacency, components, cycle_bound, neighbourhood
from jump_width_profiles_replay import bits, subsets


def trial(adj, k, h, stats):
    """A connected job D has precisely N(D) in contact with its parent."""
    live = (1 << len(adj))-1
    bags = {0}
    for _, _, bags in directory(adj, k, h, stats):
        pass
    allowed = {0}
    for bag in bags:
        allowed.update(subsets(bag, 0))
    todo = {d for b in allowed for d in components(adj, live ^ b)}
    pivot = {}
    for d in sorted(todo, key=lambda d: (d.bit_count(), d)):
        contacts = neighbourhood(adj, d)
        for z in bits(d):
            if contacts | z not in allowed:
                continue
            if all(c in pivot for c in components(adj, d ^ z)):
                pivot[d] = z
                break
    stats['jobs'] += len(todo)
    stats['allowed'] += len(allowed)
    if any(c not in pivot for c in components(adj, live)):
        stats['failures'] += 1
        return None

    tape, pending = [], [(live, 0, False)]
    while pending:
        remaining, boundary, done = pending.pop()
        if done or not remaining:
            tape.append((not remaining, tuple(v.bit_length()-1 for v in bits(boundary))))
            continue
        d = next(components(adj, remaining))
        z = pivot[d]
        contacts = neighbourhood(adj, d)
        assert not contacts & ~boundary
        pending.extend([(remaining, boundary, True), (remaining ^ d, boundary, False),
                        (d ^ z, contacts | z, False)])
    stats['tapes'] += 1
    stats['records'] += len(tape)
    return tape


def recover(n, edges, stats):
    adj = adjacency(n, edges)
    # Find the first guide just once. It need not have optimal width.
    for g in range(n+1):
        tree = guide(n, edges, g)
        if tree is not None:
            break
    h = cycle_bound(adj, tree, stats)
    for k in range(g, n+1):
        tape = trial(adj, k, h, stats)
        if tape is not None:
            return k, tape
    raise AssertionError('no passing trial')


def main():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            w, tape = recover(n, edges, stats)
            assert w == measure(n, edges, tape) == exact_width(n, edges)
    print('all labelled graphs through five', dict(sorted(stats.items())))

    rng = Random(19691)
    stats = Counter()
    for n in (6, 7, 8):
        for i in range(40):
            edges = [e for e in combinations(range(n), 2) if rng.randrange(8) <= i % 7]
            w, tape = recover(n, edges, stats)
            assert w == measure(n, edges, tape) == exact_width(n, edges)
    for n in (7, 12, 16):
        edges = [(i, (i+1) % n) for i in range(n)]
        w, tape = recover(n, edges, stats)
        assert w == measure(n, edges, tape) == 2
    print('larger graphs and three chordless cycles', dict(sorted(stats.items())))

    stats = Counter()
    for n in range(7):
        for order in orders(n):
            perm = list(range(n))
            rng.shuffle(perm)
            rel = rename(order, perm)
            arcs = covers(n, rel)
            w, tape = recover(n, arcs, stats)
            assert w == measure(n, arcs, tape) == exact_width(n, arcs)
            j, listing = on_tape(n, rel, arcs, tape)
            valid = list(extensions(n, rel))
            optimum, neg_tag = min((jumps, -tag) for jumps, tag, _ in valid)
            assert j == optimum and (j, -neg_tag, listing) in valid
    assert stats['tapes'] == 5232
    print('shuffled orders through six, both optima and tie tag', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
