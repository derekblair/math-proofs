"""Longest induced cycle by connected degree-two selections on a guide.

A row keeps the partition of active selected vertices into connected
components, and the sets of those at degree one and degree two. Its
score is the largest total number selected. Only the tests enumerate
vertex subsets of the whole graph.
"""

from collections import Counter
from itertools import combinations

from jump_width_guide_replay import guide
from jump_width_profiles_replay import bits


def adjacency(n, edges):
    adj = {1 << v: 0 for v in range(n)}
    for i, j in edges:
        if i != j:
            adj[1 << i] |= 1 << j
            adj[1 << j] |= 1 << i
    return adj


def components(adj, mask):
    while mask:
        part = todo = mask & -mask
        while todo:
            v = todo & -todo
            new = adj[v] & mask & ~part
            part |= new
            todo = (todo ^ v) | new
        yield part
        mask ^= part


def neighbourhood(adj, mask):
    out = 0
    for v in bits(mask):
        out |= adj[v]
    return out & ~mask


def merge(parts, new):
    """Take the equivalence closure of two partitions on the same set."""
    for block in new:
        keep = []
        for old in parts:
            if old & block:
                block |= old
            else:
                keep.append(old)
        parts = keep + [block]
    return tuple(sorted(parts))


def save(table, key, value):
    table[key] = max(table.get(key, -1), value)


def cycle_bound(adj, tree, stats):
    """Return max(3, maximum hole length). Triangles need no special test."""
    best = 3
    unit = {((), 0, 0): 0}

    def align(source, target, rows):
        nonlocal best
        for v in bits(source & ~target):
            out = {}
            for (parts, one, two), size in rows.items():
                if v & sum(parts):
                    if not v & two:
                        continue
                    if v in parts:
                        if len(parts) == 1:
                            best = max(best, size)
                            stats['closed'] += 1
                        continue
                    parts = tuple(sorted(c & ~v for c in parts))
                save(out, (parts, one, two & ~v), size)
            rows = out
        for v in bits(target & ~source):
            out = dict(rows)
            for (parts, one, two), size in rows.items():
                hit = adj[v] & sum(parts)
                if hit.bit_count() > 2 or hit & two:
                    continue
                a = (one ^ hit) | (v if hit.bit_count() == 1 else 0)
                b = two | (hit & one) | (v if hit.bit_count() == 2 else 0)
                save(out, (merge(parts, [v | hit]), a, b), size+1)
            rows = out
        return rows

    def join(left, right):
        out = {}
        for (p, x, y), a in left.items():
            mask = sum(p)
            for (q, u, v), b in right.items():
                if mask != sum(q):
                    continue
                one = two = 0
                for t in bits(mask):
                    d = (bool(t & x) + 2*bool(t & y) + bool(t & u)
                         + 2*bool(t & v) - (adj[t] & mask).bit_count())
                    assert d >= 0
                    if d > 2:
                        break
                    if d == 1:
                        one |= t
                    if d == 2:
                        two |= t
                else:
                    save(out, (merge(p, q), one, two), a + b - mask.bit_count())
                    stats['joined'] += 1
        return out

    pending, done = [(tree, False)], []
    while pending:
        (bag, children), ready = pending.pop()
        if not ready:
            pending.append(((bag, children), True))
            pending.extend((c, False) for c in children)
            continue
        rows = None
        for small, table in [done.pop() for _ in children] or [(0, unit)]:
            result = align(small, bag, table)
            rows = result if rows is None else join(rows, result)
        stats['peak'] = max(stats['peak'], len(rows))
        done.append((bag, rows))
    (last,) = done
    align(last[0], 0, last[1])
    return best


def literal(adj):
    best = 3
    for s in range(1 << len(adj)):
        if s.bit_count() <= best:
            continue
        if (all((adj[v] & s).bit_count() == 2 for v in bits(s))
                and next(components(adj, s)) == s):
            best = s.bit_count()
    return best


def main():
    stats = Counter()
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if code >> j & 1]
            adj = adjacency(n, edges)
            tree = guide(n, edges, 1)
            actual = cycle_bound(adj, tree, stats)
            assert actual == literal(adj), (edges, actual)
            stats[actual] += 1
    print('all labelled graphs up to six', dict(stats))
    # Force a join at a nonempty overlap. Also put a real edge in the
    # intersection, which both child degree counts already include.
    stats = Counter()
    for n in range(4, 15):
        for chord in (False, True):
            cut = n//2
            edges = [(i, (i+1) % n) for i in range(n)]
            if chord:
                edges.append((0, cut))
            adj = adjacency(n, edges)
            middle = 1 | (1 << cut)
            tree = (middle, (((1 << (cut+1))-1, ()),
                             (((1 << n) - (1 << cut)) | 1, ())))
            assert cycle_bound(adj, tree, stats) == literal(adj)
            stats['cases'] += 1
    print('two paths with shared ends, with and without closing edge', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
