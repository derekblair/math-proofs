"""Count ordered pairs of full components on a guide, then enumerate them.

Each small minimal separator S has f(S)*(f(S)-1) colourings, where f is
the number of full components. Forgetting the component labels is safe
only after enumeration. The count can certify a separate separator list.
"""
from collections import Counter, defaultdict
from itertools import combinations

from jump_width_detour_replay import shores
from jump_width_guide_replay import guide
from jump_width_holes_replay import adjacency, merge
from jump_width_profiles_replay import bits, subsets


def census(adj, tree, live, k, emit=False, *, region=None, outside=0):
    """Return the multiplicity, or all triples (S,A,B) by unranking.

    Partition () means absent, (0,) means finished. Each side may finish
    only once. Costs count forgotten separator vertices, never the bag.
    If given a region, allow at most outside separator vertices off it.
    Charge them just once, at forget, including those on both join sides.
    """
    if region is None:
        region = live
    empty = (0, (), (), 0, 0, 0, 0)
    unit = {empty: (1, [])}

    def entries():
        return defaultdict(lambda: [0, []])

    def extend(out, state, left, extra=(0, 0, 0), right=None):
        number = left[0] * (right[0] if right else 1)
        out[state][0] += number
        if emit:
            out[state][1].append((number, left, right, extra))

    def forget(p, x):
        if x in p:
            return (0,) if len(p) == 1 else None
        return tuple(sorted(c & ~x for c in p))

    def align(source, target, rows):
        for x in bits(source & ~target):
            out = entries()
            for (s, a, b, u, v, j, h), record in rows.items():
                if x & s and (j == k or not x & u & v):
                    continue
                spent = h + bool(x & s & ~region)
                if spent > outside:
                    continue
                p, q = forget(a, x), forget(b, x)
                if p is not None and q is not None:
                    extra = (x & s, x & sum(a), x & sum(b))
                    extend(out, (s & ~x, p, q, u & ~x, v & ~x, j+bool(x & s), spent), record, extra)
            rows = out
        bag = source & target
        for x in bits(target & ~source):
            out = entries()
            near = adj[x] & bag
            for (s, a, b, u, v, j, h), record in rows.items():
                la, lb = near & sum(a), near & sum(b)
                if not (la | lb):  # unused
                    extend(out, (s, a, b, u, v, j, h), record)
                if j + s.bit_count() < k:
                    extend(out, (s | x, a, b, u | (x if la else 0), v | (x if lb else 0), j, h),
                           record)
                if a != (0,) and not near & ~(s | la):
                    extend(out, (s, merge(a, [x | la]), b, u | (near & s), v, j, h), record)
                if b != (0,) and not near & ~(s | lb):
                    extend(out, (s, a, merge(b, [x | lb]), u, v | (near & s), j, h), record)
            rows, bag = out, bag | x
        return rows

    def combine(a, b):
        if sum(a) != sum(b) or a == b == (0,):
            return None
        return merge(a, b)

    def join(left, right):
        out = entries()
        for (s, a, b, u, v, j, h), lrow in left.items():
            for (t, c, d, w, z, i, g), rrow in right.items():
                if s != t or h + g > outside or j + i + s.bit_count() > k:
                    continue
                p, q = combine(a, c), combine(b, d)
                if p is not None and q is not None:
                    extend(out, (s, p, q, u | w, v | z, j+i, h+g), lrow, right=rrow)
        return out

    stack, tables = [(tree, False)], []
    while stack:
        (mask, children), ready = stack.pop()
        if not ready:
            stack.append(((mask, children), True))
            stack.extend((child, False) for child in children)
            continue
        rows, bag = None, mask & live
        for source, old in [tables.pop() for _ in children] or [(0, unit)]:
            child = align(source, bag, old)
            rows = child if rows is None else join(rows, child)
        tables.append((bag, rows))
    (root,) = tables
    final = align(root[0], 0, root[1])
    good = [record for (_, a, b, _, _, _, _), record in final.items() if a == b == (0,)]
    if not emit:
        return sum(row[0] for row in good)
    return (unrank(row, i) for row in good for i in range(row[0]))


def unrank(record, rank):
    """Blocks add at alternative predecessors and multiply at a join."""
    s = a = b = 0
    stack = [(record, rank)]
    while stack:
        (count, options), index = stack.pop()
        assert 0 <= index < count
        if options:
            for number, left, right, (x, y, z) in options:
                if index < number:
                    s, a, b = s | x, a | y, b | z
                    if right:
                        index, other = divmod(index, right[0])
                        stack.append((right, other))
                    stack.append((left, index))
                    break
                index -= number
            else:
                raise AssertionError('rank outside predecessor blocks')
    return s, a, b


def check(adj, tree, live, k, stats):
    from jump_width_holes_replay import components, neighbourhood
    want = set()
    for s in subsets(live, 0):
        if s.bit_count() > k:
            continue
        full = [d for d in components(adj, live ^ s) if neighbourhood(adj, d) & live == s]
        want.update((s, a, b) for a in full for b in full if a != b)
    count = census(adj, tree, live, k)
    got = list(census(adj, tree, live, k, True))
    assert set(got) == want and len(got) == count == len(want), (adj, live, k)
    freq = Counter(s for s, _, _ in got)
    for s, m in freq.items():
        f = shores(adj, live, s).count(s)
        assert m == f*(f-1)
    stats['queries'] += 1
    stats['triples'] += count
    stats['distinct cuts'] += len(freq)
    stats['zero'] += not count
    stats['three or more full sides'] += sum(m > 2 for m in freq.values())


def main():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            adj = adjacency(n, edges)
            tree = guide(n, edges, 1)
            for k in range(n+1):
                check(adj, tree, (1 << n)-1, k, stats)
            for i in range(n):
                check(adj, tree, (1 << i)-1, 2, stats)
    print('all graphs through five and proper prefixes', dict(sorted(stats.items())))
    stats = Counter()
    # A nonempty join with edges inside the intersection, multiple
    # components on both sides, and a component that closes in one child.
    for n in range(5, 11):
        bag = 7
        tree = (bag, tuple((bag | 1 << i, ()) for i in range(3, n)))
        edges = [(0, 1)] + [(i, j) for i in range(3, n) for j in (1, 2)]
        adj = adjacency(n, edges)
        for k in range(4):
            for mask in ((1 << n)-1, (1 << n)-2, (1 << n)-5):
                check(adj, tree, mask, k, stats)
    assert stats['three or more full sides']
    print('forced joins', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
