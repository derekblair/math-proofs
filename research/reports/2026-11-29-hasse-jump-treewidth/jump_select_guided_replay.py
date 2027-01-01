"""Guide to blocks, proposal intersections and recovery of both optima.

Reuse the graph-only guide and the component tape test. Keep even offers
containing future names, and evaluate prefix rows from the tail of finRange.
A separate elimination oracle and all linear extensions check the result.
"""

from collections import Counter
from itertools import combinations
from random import Random

from jump_guide_build_replay import check
from jump_guide_recover_replay import bag
from jump_joint_replay import extensions, on_tape
from jump_profiles_replay import covers, orders, rename
from jump_width_completion_replay import exact_width, measure
from jump_width_holes_replay import adjacency, components
from jump_width_inherit_replay import heir, small, tape
from jump_width_profiles_replay import bits
from jump_width_select_replay import passes, splits


def pieces(tree, parent, p):
    here = bag(tree)
    fresh = here & ~parent
    if tree[0] == 'tip' and fresh.bit_count() <= p:
        if fresh:
            yield fresh
    else:
        yield from bits(fresh)
        for child in tree[2:]:
            yield from pieces(child, here, p)


def offers(full, blocks, b, k):
    local = set(small(full, b))
    return set(small(full, 3*b)) | {s | u for c in blocks for s in small(c, k) for u in local}


def recover(adj, edges, layouts, stats):
    n, full = len(adj), sum(adj)
    expected = exact_width(n, edges)
    tests = list(splits(adj))
    for k in range(n+1):
        lists = [offers(full, blocks, b, k) for blocks, b in layouts]
        common = set.intersection(*lists)
        stats['offers removed'] += len(lists[0] - common)
        assert all(s in common for s in small(full, k) if passes(s, tests))
        old, rows = 0, {0}
        unions = {s | t for s in common for t in common if (s | t).bit_count() <= k+1}
        for v in reversed(list(adj)):
            fresh = {heir(adj, old, v, row) for row in rows}
            fresh.update(s | v for s in common)
            rows = unions | {row for row in fresh if row.bit_count() <= k+1}
            old |= v
            stats['prefixes'] += 1
            stats['future rows'] += sum(bool(row & ~old) for row in rows)
        out = tape(adj, rows)
        if out is not None:
            assert k == expected == measure(n, edges, out)
            assert len(out) == 2*n+1
            stats['solved'] += 1
            return out
        assert k < expected
        stats['rejections'] += 1
    raise AssertionError('no passing budget')


def trial(n, edges, t, p, stats):
    adj = adjacency(n, edges)
    full = sum(adj)
    tree = check(adj, t, p, Counter())
    if tree is None:
        stats['guide failure'] += 1
        return
    blocks = list(pieces(tree, 0, p)) if n else [0]
    assert len(blocks) <= max(n, 1)
    assert all(c.bit_count() <= p for c in blocks)
    assert sum(blocks) == full and sum(c.bit_count() for c in blocks) == n
    stats['blocks'] += len(blocks)
    # Components form a second layout with cover budget zero.
    base = list(components(adj, full)) if n else [0]
    layouts = [(blocks, 5*t+1), (base, 0)]
    plain = recover(adj, edges, layouts[:1], stats)
    recover(adj, edges, layouts, stats)
    return plain


def main():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            for p in sorted({1, max(1, n)}):
                trial(n, edges, 0, p, stats)
    assert stats['offers removed'] and stats['future rows'] and stats['guide failure']
    print('labelled graphs through five', dict(sorted(stats.items())))

    rng = Random(19699)
    stats = Counter()
    for n in range(7):
        for i, source in enumerate(orders(n)):
            if n == 6 and i % 17:
                continue
            perm = list(range(n))
            rng.shuffle(perm)
            order = rename(source, perm)
            arcs = covers(n, order)
            out = trial(n, arcs, 1, max(1, n), stats)
            jumps, word = on_tape(n, order, arcs, out)
            valid = list(extensions(n, order))
            best, tag = min((j, -t) for j, t, _ in valid)
            assert jumps == best and (jumps, -tag, word) in valid
            stats['orders'] += 1
    print('shuffled orders through six', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
