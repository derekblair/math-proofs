"""Index the selected ordered pairs of full components on an ordinary guide.

The count and random access use only bag tables, without listing offers,
cuts or colourings. One small pass and one pass per eligible disjoint block
contribute separate root intervals. In particular, the charged passes never
unrank smaller cuts. Direct subset enumeration is confined to the tests.
"""

from bisect import bisect_right
from collections import Counter, defaultdict
from itertools import combinations

from jump_width_guide_replay import guide
from jump_width_holes_replay import adjacency, components, neighbourhood
from jump_width_profiles_replay import bits, subsets


class Record:
    """Cumulative endpoints of alternative predecessor products."""

    __slots__ = 'count', 'ends', 'choices'

    def __init__(self, count=0):
        self.count = count
        self.ends = []
        self.choices = []

    def add(self, left, right=None, forgotten=(0, 0, 0)):
        self.count += left.count * (right.count if right else 1)
        self.ends.append(self.count)
        self.choices.append((left, right, forgotten))

    def read(self, rank):
        if rank < 0 or rank >= self.count:
            raise IndexError(rank)
        pending = [(self, rank)]
        s = a = b = 0
        while pending:
            node, i = pending.pop()
            if not node.choices:
                assert node.count == 1 and i == 0
                continue
            j = bisect_right(node.ends, i)
            if j:
                i -= node.ends[j-1]
            left, right, (x, y, z) = node.choices[j]
            assert not (s | a | b) & (x | y | z)
            s, a, b = s | x, a | y, b | z
            if right:
                i, rem = divmod(i, right.count)
                pending.append((right, rem))
            pending.append((left, i))
        return s, a, b


def program(adj, tree, live):
    """Lift each child to the parent bag, joining siblings at equal bags."""
    pending = [(tree, 0, False)]
    while pending:
        (mask, children), parent, ready = pending.pop()
        bag = mask & live
        if not ready:
            pending.append(((mask, children), parent, True))
            pending.extend((child, bag, False) for child in reversed(children))
            continue
        if children:
            for _ in children[1:]:
                yield 'join', 0, 0
        else:
            yield 'start', 0, 0
            for x in bits(bag):
                yield 'add', x, adj[x] & bag & (x-1)
        for x in bits(bag & ~parent):
            yield 'drop', x, 0
        common = bag & parent
        for x in bits(parent & ~bag):
            yield 'add', x, adj[x] & common
            common |= x


def attach(partition, new, touch):
    """Unite a new block with all previously connected classes it meets."""
    keep = []
    for block in partition:
        if block & touch:
            new |= block
        else:
            keep.append(block)
    keep.append(new)
    return tuple(sorted(keep))


def close(left, right):
    # None means finished, () unused. Two finished pieces are incompatible.
    if left is None or right is None:
        assert left == () or right == ()
        return None
    for group in right:
        left = attach(left, group, group)
    return left


def table():
    # Group by the whole colouring (S,A,B), with O its bag complement.
    return defaultdict(lambda: defaultdict(Record))


def introduce(rows, x, near, region, k, quota):
    out = table()
    for (s, a, b), group in rows.items():
        sa = s & near
        la, lb = a & near, b & near
        for (p, q, u, v, j, h), prev in group.items():
            if not (la | lb):  # O
                out[s, a, b][p, q, u, v, j, h].add(prev)
            if j + s.bit_count() < k and h + ((s | x) & ~region).bit_count() <= quota:
                out[s | x, a, b][p, q, u | (x if la else 0), v | (x if lb else 0), j, h].add(prev)
            if p is not None and not near & ~(s | a):
                out[s, a | x, b][attach(p, x, la), q, u | sa, v, j, h].add(prev)
            if q is not None and not near & ~(s | b):
                out[s, a, b | x][p, attach(q, x, lb), u, v | sa, j, h].add(prev)
    return out


def forget(rows, x, region):
    out = table()
    for (s, a, b), group in rows.items():
        target = (s & ~x, a & ~x, b & ~x)
        extra = (x & s, x & a, x & b)
        for (p, q, u, v, j, h), prev in group.items():
            if x & s:
                if not x & u & v:
                    continue
                j += 1
                h += int(not x & region)
            elif x & a:
                if x in p and len(p) != 1:
                    continue
                p = None if x in p else tuple(sorted(c & ~x for c in p))
            elif x & b:
                if x in q and len(q) != 1:
                    continue
                q = None if x in q else tuple(sorted(c & ~x for c in q))
            out[target][p, q, u & ~x, v & ~x, j, h].add(prev, forgotten=extra)
    return out


def join(left, right, region, k, quota):
    out = table()
    for colours, group in left.items():
        others = right.get(colours)
        if not others:
            continue
        s = colours[0]
        room, free = k - s.bit_count(), quota - (s & ~region).bit_count()
        for (p, q, u, v, j, h), lrow in group.items():
            for (r, t, w, z, i, g), rrow in others.items():
                if i+j > room or h+g > free or p is r is None or q is t is None:
                    continue
                key = (close(p, r), close(q, t), u | w, v | z, j+i, h+g)
                out[colours][key].add(lrow, rrow)
    return out


def roots(steps, region, k, quota):
    stack = []
    for op, x, near in steps:
        if op == 'start':
            rows = table()
            rows[0, 0, 0][(), (), 0, 0, 0, 0] = Record(1)
        elif op == 'add':
            rows = introduce(stack.pop(), x, near, region, k, quota)
        elif op == 'drop':
            rows = forget(stack.pop(), x, region)
        else:
            assert op == 'join'
            right, left = stack.pop(), stack.pop()
            rows = join(left, right, region, k, quota)
        stack.append(rows)
    (final,) = stack
    return {(j, h): rec for (p, q, u, v, j, h), rec in final[0, 0, 0].items()
            if p is q is None}


def index(adj, tree, live, k, blocks, b):
    """Return the random-access record and masses by block, size, outsiders.

    The caller supplies a tree decomposition of the full graph. The small
    pass uses the whole prefix as its region, giving zero outsiders.
    """
    if k < 0 or b < 0:
        raise ValueError('negative budget')
    seen = 0
    split = min(k, 3*b)
    passes = [(None, live, 0, split, 0)]
    for d in sorted(blocks):
        if seen & d:
            raise ValueError('overlapping blocks')
        seen |= d
        cap = min(k, (d & live).bit_count()+b)
        if split < cap:
            passes.append((d, d & live, split+1, cap, b))
    steps = tuple(program(adj, tree, live))
    result, masses = Record(), {}
    for label, region, low, high, quota in passes:
        for (j, h), rec in sorted(roots(steps, region, high, quota).items()):
            assert j <= high and h <= quota
            if j >= low:
                masses[label, j, h] = rec.count
                result.add(rec)
    return result, masses


def verify(adj, tree, live, k, blocks, b, stats):
    record, masses = index(adj, tree, live, k, blocks, b)
    want, histogram = set(), Counter()
    for s in subsets(live, 0):
        j = s.bit_count()
        if j > k:
            continue
        full = [a for a in components(adj, live ^ s) if neighbourhood(adj, a) & live == s]
        if j <= 3*b:
            key = (None, j, 0)
        else:
            hits = [d for d in blocks if (s & ~d).bit_count() <= b]
            if not hits:
                stats['excluded'] += len(full) * (len(full)-1)
                continue
            (d,) = hits
            key = (d, j, (s & ~d).bit_count())
        for a in full:
            for c in full:
                if a != c:
                    histogram[key] += 1
                    want.add((s, a, c))
    assert masses == histogram and record.count == len(want)
    assert {record.read(i) for i in reversed(range(record.count))} == want
    for invalid in (-1, record.count):
        try:
            record.read(invalid)
        except IndexError:
            continue
        raise AssertionError('accepted invalid rank')
    stats['queries'] += 1
    stats['all ranks'] += record.count
    stats['charged ranks'] += sum(w for (d, _, _), w in masses.items() if d is not None)
    stats['empty'] += not record.count


def small_tests():
    stats = Counter()
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            adj = adjacency(n, edges)
            tree = guide(n, edges, 1)
            full = sum(adj)
            for live in subsets(full, 0):
                for k in range(n+1):
                    verify(adj, tree, live, k, (full & 5, full & 10), 0, stats)
                    verify(adj, tree, live, k, (), 1, stats)
    # Joins with shared separator names, including a positive outsider cost.
    adj = adjacency(7, [(i, j) for i in range(2) for j in range(2, 7)])
    tree = (3, tuple((3 | x, ()) for x in bits(124)))
    for live in (127, 63, 95, 125, 124):
        for blocks in ((3, 60, 64), (3, 12, 112), (3, 124)):
            for k in range(8):
                verify(adj, tree, live, k, blocks, 1, stats)
    try:
        index(adj, tree, 127, 5, (28, 56), 1)
    except ValueError:
        pass
    else:
        raise AssertionError('overlapping blocks accepted')
    # Joining {0,1} and {1,2} must yield a single active side. The other
    # side, {7}, has already closed, and each cut vertex gets its two
    # neighbour bits from different children.
    adj = adjacency(8, [(0, 3), (3, 1), (1, 4), (4, 2),
                        (5, 3), (6, 4), (5, 7), (6, 7)])
    tree = (103, ((43, ()), (86, ()), (224, ())))
    verify(adj, tree, 255, 2, (96, 24), 0, stats)
    record, masses = index(adj, tree, 255, 2, (96,), 0)
    assert masses == {(96, 2, 0): 2}
    assert {record.read(0), record.read(1)} == {(96, 31, 128), (96, 128, 31)}
    assert stats['charged ranks'] and stats['excluded']
    print('all induced sets through four and forced joins', dict(sorted(stats.items())))


def arms_test(r, length):
    edges, arms = [], []
    for i in range(r):
        start = 2+i*(length-1)
        path = [0, *range(start, start+length-1), 1]
        edges.extend(zip(path, path[1:]))
        arms.append(sum(1 << x for x in path[1:-1]))
    n = 2+r*(length-1)
    full = (1 << n)-1
    adj, tree = adjacency(n, edges), guide(n, edges, 2)
    # A nonadjacent pair on one path, except the pair of common ends,
    # has two full sides. Deleting the common ends gives r full sides.
    small = r*(length*(length-1)-2) + r*(r-1)
    large = 2*(length-1)**r
    selected, masses = index(adj, tree, full, r, [1, 2, *arms], 2)
    assert selected.count == small and masses == {(None, 2, 0): small}
    # Bundle all but two arms into one block. Each transversal now has
    # exactly two outsiders, and every rank in its class is reachable.
    block = full ^ arms[0] ^ arms[1]
    joined, masses = index(adj, tree, full, r, [block, *arms[:2]], 2)
    assert masses == {(None, 2, 0): small, (block, r, 2): large}
    assert joined.count == small + large
    probes = [0, small-1, small, small+large//2, joined.count-1]
    reads = [joined.read(i) for i in probes]
    assert len(set(reads)) == len(probes)
    for i, (s, a, c) in zip(probes, reads):
        assert s.bit_count() == (2 if i < small else r)
        full_sides = [d for d in components(adj, full ^ s) if neighbourhood(adj, d) == s]
        assert a != c and a in full_sides and c in full_sides
        if i >= small:
            assert all((s & arm).bit_count() == 1 for arm in arms)
    print('arms, length, separate, bundled, ranks probed', r, length,
          selected.count, joined.count, len(reads))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    small_tests()
    arms_test(10, 8)
    arms_test(24, 8)
