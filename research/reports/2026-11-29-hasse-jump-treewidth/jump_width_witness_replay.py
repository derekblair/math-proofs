"""Recover a short tape from an accepting profile without pair trials.

Carry the actual bags aligned to each reduced load. Forgotten side
branches contribute only their bags. The extraction uses co-occurrence,
so we need neither parent pointers nor further width decisions.
"""

from collections import Counter, defaultdict
from itertools import combinations, product

from jump_joint_replay import on_tape, extensions
from jump_profiles_replay import covers, orders
from jump_width_completion_replay import exact_width, extract, measure
from jump_width_guide_replay import guide
from jump_width_profiles_replay import bits, intervals, shape, stems, support, typical


# A cell is (upper load, nonempty block of actual bag masks).
# A node is (boundary mask, cells, children, detached bag masks).
def key(tree):
    b, cells, cs, _ = tree
    return b, tuple(x for x, _ in cells), tuple(map(key, cs))


def bags(tree):
    _, cells, cs, lost = tree
    return lost + tuple(b for _, block in cells for b in block) + tuple(
        b for c in cs for b in bags(c))


def shorten(cells):
    """Move all intermediate bags into the larger endpoint's block."""
    out = []
    for x, block in cells:
        if out and out[-1][0] == x:
            out[-1] = x, out[-1][1] + block
            continue
        out.append((x, block))
        while len(out) >= 3:
            lo = hi = out[-2][0]
            for i in range(len(out)-3, -1, -1):
                y = out[i][0]
                if min(x, y) <= lo and hi <= max(x, y):
                    middle = tuple(b for _, bs in out[i+1:-1] for b in bs)
                    if x > y:
                        out[-1] = x, middle + out[-1][1]
                    else:
                        out[i] = y, out[i][1] + middle
                    del out[i+1:-1]
                    break
                lo, hi = min(lo, y), max(hi, y)
            else:
                break
    assert tuple(x for x, _ in out) == typical(tuple(x for x, _ in cells))
    return tuple(out)


def pack(mask, cells, kids, lost=()):
    kept = []
    for c in kids:
        if c[2] or c[0] & ~mask:
            kept.append(c)
        else:
            lost += bags(c)
    if not kept:
        x, block = cells[0]
        lost += block[1:] + tuple(b for _, bs in cells[1:] for b in bs)
        return mask, ((x, block[:1]),), (), lost
    if len(kept) == 1 and kept[0][0] == mask:
        _, tail, kept, dropped = kept[0]
        lost += dropped
        cells += tail
    return mask, shorten(cells), tuple(kept), lost


def forget(tree, bit):
    mask, cells, cs, lost = tree
    if mask & bit:
        cells = tuple((x+1, block) for x, block in cells)
    return pack(mask & ~bit, cells, tuple(forget(c, bit) for c in cs), lost)


def fresh(stem):
    b, _, cs = stem
    return b, ((0, (b,)),), tuple(map(fresh, cs)), ()


def copy_cell(cell, again):
    x, block = cell
    return (x, block[-1:]) if again else cell


def mark(tree, bit, need, cap, start=False):
    mask, cells, cs, lost = tree
    n = len(cells)
    if not start:
        for i, c in enumerate(cs):
            for u in mark(c, bit, need, cap):
                yield pack(mask, cells, cs[:i] + (u,) + cs[i+1:], lost)
        for stem in stems(mask, bit, need, cap):
            new = fresh(stem)
            for end in range(1, n+1):
                repeat = (copy_cell(cells[end-1], True),)
                for rest in (cells[end:], repeat + cells[end:]):
                    tail = ((mask, rest, cs, ()),) if rest else cs
                    if len(tail) < 2:
                        for i in range(len(tail)+1):
                            yield pack(mask, cells[:end], tail[:i] + (new,) + tail[i:], lost)

    missing = need & ~mask
    for pre, mid, post in intervals(tuple(range(n)), start, n):
        if max(cells[i][0] for i in mid) + mask.bit_count() >= cap:
            continue
        body = []
        for i in mid:
            x, block = copy_cell(cells[i], i < len(pre))
            body.append((x, tuple(b | bit for b in block)))
        if post:
            if missing:
                continue
            tail = tuple(copy_cell(cells[i], i <= mid[-1]) for i in post)
            options = [((mask, tail, cs, ()),)]
        else:
            parts = [missing & support(c) for c in cs]
            if sum(parts) != missing:
                continue
            options = product(*(list(mark(c, bit, p, cap, True)) + ([] if p else [c])
                                for c, p in zip(cs, parts)))
        for children in options:
            node = pack(mask | bit, tuple(body), children, lost)
            yield pack(mask, cells[:len(pre)], (node,)) if pre else node


def walks(a, b, room, i=0, j=0, stay_a=False, stay_b=False):
    x, left = copy_cell(a[i], stay_a)
    y, right = copy_cell(b[j], stay_b)
    if x+y > room:
        return
    # Zip to the longer length, repeating the last bag of the shorter.
    block = tuple(left[min(r, len(left)-1)] | right[min(r, len(right)-1)]
                  for r in range(max(len(left), len(right))))
    cell = (x+y, block)
    if i+1 == len(a) and j+1 == len(b):
        yield (cell,)
    for di, dj in ((1, 0), (0, 1), (1, 1)):
        if i+di < len(a) and j+dj < len(b):
            for w in walks(a, b, room, i+di, j+dj, not di, not dj):
                yield (cell,) + w


def combine(a, b, cap):
    mask, cells, cs, lost = a
    paths = {}
    for w in walks(cells, b[1], cap-mask.bit_count()):
        reduced = shorten(w)
        paths.setdefault(tuple(x for x, _ in reduced), reduced)
    if paths:
        for children in product(*(combine(c, d, cap) for c, d in zip(cs, b[2]))):
            for w in paths.values():
                yield mask, w, children, lost + b[3]


def join(left, right, cap):
    groups = defaultdict(list)
    for k, b in right.items():
        groups[shape(k)].append(b)
    for k, a in left.items():
        for b in groups[shape(k)]:
            yield from combine(a, b, cap)


def witness(tree, adj, cap, stats):
    """Return the realized bag family of a successful row, or None."""
    def collect(options):
        result = {}
        for u in options:
            result.setdefault(key(u), u)
        stats["peak"] = max(stats["peak"], len(result))
        return result

    pending, done = [(tree, False)], []
    while pending:
        (bag, children), ready = pending.pop()
        if not ready:
            pending.append(((bag, children), True))
            pending.extend((c, False) for c in children)
            continue
        tables = [done.pop() for _ in children] or [(0, collect([fresh((0, (0,), ()))]))]
        result = None
        for boundary, table in tables:
            for bit in bits(boundary & ~bag):
                table = collect(forget(t, bit) for t in table.values())
            boundary &= bag
            while boundary != bag:
                bit = max(bits(bag & ~boundary),
                          key=lambda x: (adj[x] & (boundary or bag)).bit_count())
                table = collect(u for t in table.values()
                                for u in mark(t, bit, adj[bit] & boundary, cap))
                boundary |= bit
            if result is None:
                result = table
            else:
                stats["joins"] += 1
                result = collect(join(result, table, cap))
            if not result:
                return None
        done.append((bag, result))
    return bags(next(iter(done[0][1].values())))


def recover(n, edges, stats):
    """Use the first successful budget and no further decision calls."""
    edges = frozenset((min(x, y), max(x, y)) for x, y in edges)
    adj = {1 << i: 0 for i in range(n)}
    for u, v in edges:
        adj[1 << u] |= 1 << v
        adj[1 << v] |= 1 << u
    for k in range(n+1):
        tree = guide(n, edges, k)
        family = None if tree is None else witness(tree, adj, k+1, stats)
        if family is not None:
            break
    else:
        raise AssertionError("no successful width")
    assert all(b.bit_count() <= k+1 for b in family)
    assert all(any(b & bit for b in family) for bit in adj)
    h = {e for b in family for e in combinations((i for i in range(n) if b >> i & 1), 2)}
    assert set(edges) <= h
    tape = extract(range(n), edges, h)
    assert measure(n, edges, tape) == k
    stats["graphs"] += 1
    stats["rejections"] += k
    stats["witness bags"] += len(family)
    stats["nonmaximal"] += len(h) < k*n - k*(k+1)//2
    stats["records"] += len(tape)
    return k, tape


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    tests = Counter()
    for n in range(5):
        pairs = tuple(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            w, _ = recover(n, edges, tests)
            assert exact_width(n, edges) == w
    # Width-three graph with a width-four guide, and two overlapping pieces.
    for n, edges in [(6, [(u, v) for u in (0, 1, 4) for v in (2, 3, 5)] + [(1, 4)]),
                     (8, [(u, v) for u in (0, 1) for v in range(2, 8)]),
                     (8, [(i, j) for i in range(8) for j in range(i+1, min(i+3, 8))])]:
        w, _ = recover(n, edges, tests)
        assert exact_width(n, edges) == w
    print("direct tapes, arbitrary graphs", dict(sorted(tests.items())))
    orders_tested = Counter()
    for n in range(6):
        for order in orders(n):
            arcs = covers(n, order)
            w, tape = recover(n, arcs, orders_tested)
            assert exact_width(n, arcs) == w
            jumps, word = on_tape(n, order, arcs, tape)
            feasible = list(extensions(n, order))
            best = min(j for j, _, _ in feasible)
            tag = max(t for j, t, _ in feasible if j == best)
            assert jumps == best and (best, tag, word) in feasible
    assert orders_tested['graphs'] == 408 and orders_tested['nonmaximal']
    print("both optima, naturally numbered orders through five", dict(sorted(orders_tested.items())))


if __name__ == '__main__':
    main()
