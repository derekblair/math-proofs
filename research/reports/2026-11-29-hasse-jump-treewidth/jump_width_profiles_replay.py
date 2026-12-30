"""Exact graph width by pruned boundary trees with typical load sequences.

Each entry (mask, loads, children) stands for one maximal constant-mask
path, ending at the fork if there is one. Its last node carries the
ordered children. Loads count vertices outside the current boundary.
Only the finite tests use an independent width oracle.
"""

from collections import Counter, defaultdict
from itertools import combinations, product

from jump_width_guide_replay import guide


def typical(word):
    """Drop equal neighbors and shorten intervals bracketed by their ends."""
    seq = []
    for x in word:
        if seq and seq[-1] == x:
            continue
        seq.append(x)
        # All proper prefixes were reduced. Only a suffix can shorten.
        while len(seq) > 2:
            lo = hi = seq[-2]
            for i in range(len(seq)-3, -1, -1):
                y = seq[i]
                if min(x, y) <= lo and hi <= max(x, y):
                    del seq[i+1:-1]
                    break
                lo, hi = min(lo, y), max(hi, y)
            else:
                break
    return tuple(seq)


def pack(mask, loads, kids):
    """Keep just paths to first occurrences, even after losing a fork."""
    kids = tuple(c for c in kids if c[2] or c[0] & ~mask)
    if not kids:
        return mask, loads[:1], ()
    if len(kids) == 1 and kids[0][0] == mask:
        loads += kids[0][1]
        kids = kids[0][2]
    return mask, typical(loads), kids


def forget(tree, bit):
    mask, loads, kids = tree
    if mask & bit:
        loads = tuple(x+1 for x in loads)
    return pack(mask & ~bit, loads, tuple(forget(c, bit) for c in kids))


def sums(a, b, room):
    """Align two words. No step repeats both entries."""
    total = a[0] + b[0]
    if total > room:
        return
    if len(a) == len(b) == 1:
        yield (total,)
    for i, j in ((1, 0), (0, 1), (1, 1)):
        if i < len(a) and j < len(b):
            for rest in sums(a[i:], b[j:], room):
                yield (total,) + rest


def shape(tree):
    mask, _, kids = tree
    return mask, tuple(map(shape, kids))


def combine(a, b, cap):
    mask, loads, kids = a
    options = {typical(w) for w in sums(loads, b[1], cap-mask.bit_count())}
    if options:
        for cs in product(*(combine(x, y, cap) for x, y in zip(kids, b[2]))):
            for w in options:
                yield mask, w, cs


def join(left, right, cap):
    by_shape = defaultdict(list)
    for b in right:
        by_shape[shape(b)].append(b)
    return {t for a in left for b in by_shape[shape(a)] for t in combine(a, b, cap)}


def subsets(mask, need):
    if not need & ~mask:
        extra = mask ^ need
        part = extra
        while True:
            yield need | part
            if not part:
                break
            part = (part-1) & extra


def stems(mask, bit, need, cap, first=True):
    # A new highest occurrence outside the old tree. The old names can
    # only disappear on the way down. No interior vertex is needed.
    for b in subsets(mask, need):
        if b.bit_count() < cap:
            yield b | bit, (0,), ()
        if first or b != mask:
            for child in stems(b, bit, need, cap, False):
                yield b, (0,), (child,)


def intervals(w, start, room):
    # There are two changes at most, so three copies of an entry suffice.
    for i in range(1 if start else len(w)):
        for j in range(i, len(w)):
            mid = w[i:j+1]
            if max(mid) > room:
                break
            for before in (((),) if start else (w[:i], w[:i+1])):
                for after in (w[j+1:], w[j:]):
                    yield before, mid, after


def mark(tree, bit, need, cap, start=False):
    """Connected nonempty marking. If start, it includes the first node."""
    mask, w, kids = tree
    if not start:
        for i, c in enumerate(kids):
            for new in mark(c, bit, need, cap):
                yield pack(mask, w, kids[:i] + (new,) + kids[i+1:])
        for stem in stems(mask, bit, need, cap):
            # Insert a fork inside this path, possibly splitting one entry.
            for end in range(1, len(w)+1):
                for rest in (w[end:], w[end-1:]):
                    tail = ((mask, rest, kids),) if rest else kids
                    if len(tail) < 2:
                        for i in range(len(tail)+1):
                            yield pack(mask, w[:end], tail[:i] + (stem,) + tail[i:])

    # Every required neighbor still missing must occur below a marked
    # last node, and in exactly one of its children.
    missing = need & ~mask
    for pre, mid, post in intervals(w, start, cap-mask.bit_count()-1):
        if post:
            if missing:
                continue
            options = [((mask, post, kids),)]
        else:
            parts = [missing & support(c) for c in kids]
            if sum(parts) != missing:
                continue
            choices = []
            for c, part in zip(kids, parts):
                child = list(mark(c, bit, part, cap, True))
                if not part:
                    child.append(c)
                choices.append(child)
            options = product(*choices)
        for cs in options:
            node = pack(mask | bit, mid, cs)
            yield pack(mask, pre, (node,)) if pre else node


def support(tree):
    result = tree[0]
    for c in tree[2]:
        result |= support(c)
    return result


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask-1


def profiles(tree, adj, cap, stats):
    """Evaluate induced subgraphs bottom-up with an explicit guide stack."""
    pending, done = [(tree, False)], []
    while pending:
        (bag, children), ready = pending.pop()
        if not ready:
            pending.append(((bag, children), True))
            pending.extend((c, False) for c in children)
            continue
        tables = [done.pop() for _ in children] or [(0, {(0, (0,), ())})]
        result = None
        for boundary, table in tables:
            for bit in bits(boundary & ~bag):
                table = {forget(t, bit) for t in table}
                stats['forgotten'] += 1
            boundary &= bag
            while boundary != bag:
                # Ordering the newcomers does not affect the induced graph.
                bit = max(bits(bag & ~boundary),
                          key=lambda x: (adj[x] & (boundary or bag)).bit_count())
                need = adj[bit] & boundary
                table = {u for t in table for u in mark(t, bit, need, cap)}
                stats['introduced'] += 1
                stats['peak'] = max(stats['peak'], len(table))
                boundary |= bit
            if result is None:
                result = table
            else:
                result = join(result, table, cap)
                stats['joins'] += 1
                stats['peak'] = max(stats['peak'], len(result))
            if not result:
                return False
        done.append((bag, result))
    assert len(done) == 1
    return bool(done[0][1])


def decide(n, edges, k, *, force=False, stats=None):
    """Test tw <= k. Force bypasses two cheap sufficient tests in replays."""
    if stats is None:
        stats = Counter()
    edges = tuple(edges)
    tree = guide(n, edges, k)
    if tree is None:
        stats['no guide'] += 1
        return False
    adj = {1 << i: 0 for i in range(n)}
    for u, v in edges:
        if u != v:
            adj[1 << u] |= 1 << v
            adj[1 << v] |= 1 << u
    if not force:
        todo = [tree]
        while todo:
            mask, cs = todo.pop()
            if mask.bit_count() > k+1:
                break
            todo.extend(cs)
        else:
            stats['fits'] += 1
            return True
        # Every nonempty induced subgraph of a width-k graph has a
        # vertex of degree at most k. No fill edges in this test.
        live = (1 << n)-1
        while live:
            v = next((b for b in bits(live) if (live & adj[b]).bit_count() <= k), 0)
            if not v:
                stats['degree'] += 1
                return False
            live ^= v
    answer = profiles(tree, adj, k+1, stats)
    stats['profile yes' if answer else 'profile no'] += 1
    return answer


def check_graphs():
    from jump_width_completion_replay import exact_width
    stats = Counter()
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            w = exact_width(n, edges)
            for k in range(3):
                assert decide(n, edges, k, force=True, stats=stats) == (w <= k)
    assert stats['profile yes'] + stats['profile no'] == 3300
    print("all simple graphs through five, forced profiles for budgets 0 to 2",
          dict(sorted(stats.items())))
    # A cable of triangles, two fans sharing a base and a subdivided K4.
    # Force joins above nonempty overlaps as well as disconnected graphs.
    cases = [(8, [(i, j) for i in range(8) for j in range(i+1, min(i+3, 8))]),
             (7, [(i, j) for i in (0, 1) for j in range(2, 7)]),
             (5, [(0, 4), (1, 4)] + list(combinations(range(4), 2))[1:])]
    extra = Counter()
    for n, edges in cases:
        w = exact_width(n, edges)
        for k in (1, 2):
            assert decide(n, edges, k, force=True, stats=extra) == (w <= k)
    # The greedy guide has width four. Its first elimination creates a K5.
    edges = [(u, v) for u in (0, 1, 4) for v in (2, 3, 5)] + [(1, 4)]
    assert exact_width(6, edges) == 3
    assert decide(6, edges, 3, stats=extra)
    assert extra['profile yes'] == 3 and extra['profile no'] == 4
    print("overlapping pieces, subdivision and strict guide overestimate",
          dict(sorted(extra.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    check_graphs()
