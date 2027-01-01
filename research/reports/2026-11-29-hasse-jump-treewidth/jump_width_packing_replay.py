"""Distant contacts on one side of two connected anticomplete sets.

Try every choice of r+1 contacts in A. Guide rows certify connectivity
of A and B and enforce 1-Lipschitz potentials on the edges of A.
An outside vertex forgotten after seeing B certifies all contacts
adjacent to it, even when the contacts have already been forgotten.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from jump_width_guide_replay import guide
from jump_width_holes_replay import adjacency, bits, components, merge, neighbourhood


# Empty partition means unused. A closed side can never grow again.
CLOSED = (0,)


def forget(parts, v):
    if not v & sum(parts):
        return parts
    if v in parts:
        return CLOSED if len(parts) == 1 else None
    return tuple(sorted(c & ~v for c in parts))


def combine(p, q):
    if p == CLOSED or q == CLOSED:
        return None if p and q else CLOSED
    return merge(p, q)


def fixed(adj, tree, marks, limit, stats):
    """Test one ordered choice of marked vertices, allowing a shared witness."""
    selected = sum(marks)
    forbidden = selected | neighbourhood(adj, selected)
    cap = limit + 1
    # Each pair of marks differs by cap in at least one coordinate.
    # For unmarked vertices, actual truncated distances are positive.
    sources = marks[:-1]
    regular = list(product(range(1, cap + 1), repeat=len(sources)))
    potentials = {v: [tuple(0 if v == u else cap for u in sources)]
                  for v in marks}

    def introduce(rows, bag, v):
        out = set()
        neighbours = adj[v] & bag
        for p, q, labels, seen, hit in rows:
            a, b = sum(p), sum(q)
            if not v & selected:
                # Leave v outside. Remember whether it has seen a B vertex.
                flag = v if neighbours & b else 0
                out.add((p, q, labels, seen | flag, hit))
                if q != CLOSED and not neighbours & a and not v & forbidden:
                    # Add v to B. Earlier outside neighbours can now witness.
                    new = merge(q, [v | (neighbours & b)])
                    out.add((p, new, labels, seen | (neighbours & ~b), hit))
            if p == CLOSED or neighbours & b:
                continue
            new = merge(p, [v | (neighbours & a)])
            incident = [old for u, old in labels if u & neighbours]
            for vector in potentials.get(v, regular):
                if all(abs(x-y) <= 1 for old in incident for x, y in zip(old, vector)):
                    lab = tuple(sorted(labels + ((v, vector),)))
                    out.add((new, q, lab, seen, hit))
        stats['peak'] = max(stats['peak'], len(out))
        return out

    def align(source, target, rows):
        for v in bits(source & ~target):
            out = set()
            for p, q, labels, seen, hit in rows:
                left, right = forget(p, v), forget(q, v)
                if left is None or right is None:
                    continue
                lab = tuple(pair for pair in labels if pair[0] != v)
                if seen & v:
                    hit |= adj[v] & selected
                out.add((left, right, lab, seen & ~v, hit))
            rows = out
        bag = source & target
        for v in bits(target & ~source):
            rows = introduce(rows, bag, v)
            bag |= v
        return rows

    def join(rows, other):
        # Labels name every current A vertex, so matching the labels and
        # B mask also matches all three membership choices in the bag.
        index = defaultdict(list)
        for p, q, labels, seen, hit in other:
            index[sum(q), labels].append((p, q, seen, hit))
        out = set()
        for p, q, labels, seen, hit in rows:
            for u, v, flags, covered in index[sum(q), labels]:
                left, right = combine(p, u), combine(q, v)
                if left is not None and right is not None:
                    out.add((left, right, labels, seen | flags, hit | covered))
                    stats['joined'] += 1
        stats['peak'] = max(stats['peak'], len(out))
        return out

    unit = {((), (), (), 0, 0)}
    pending, done = [(tree, False)], []
    while pending:
        (bag, children), ready = pending.pop()
        if not ready:
            pending.append(((bag, children), True))
            pending.extend((child, False) for child in children)
            continue
        rows = None
        for small, table in [done.pop() for _ in children] or [(0, unit)]:
            result = align(small, bag, table)
            rows = result if rows is None else join(rows, result)
        if not rows:
            return False
        done.append((bag, rows))
    ((bag, rows),) = done
    return (CLOSED, CLOSED, (), 0, selected) in align(bag, 0, rows)


def obstruction(adj, tree, r, limit, stats):
    """Is there a packing strictly larger than r at distance strictly above limit?"""
    for marks in combinations(adj, r+1):
        if limit and any(adj[x] & y for x, y in combinations(marks, 2)):
            continue
        stats['trials'] += 1
        if fixed(adj, tree, marks, limit, stats):
            return True
    return False


def literal(adj, limit):
    """Largest packing by induced-subset scans and actual distances inside A."""
    connected = [s for s in range(1, 1 << len(adj)) if next(components(adj, s)) == s]
    boundary = {s: neighbourhood(adj, s) for s in connected}
    best = 0
    for a in connected:
        if a.bit_count() <= best:
            continue
        balls = {}
        for v in bits(a):
            ball = v
            for _ in range(limit):
                ball |= neighbourhood(adj, ball) & a
            balls[v] = ball
        for b in connected:
            if (a | boundary[a]) & b:
                continue
            outside = boundary[a] & boundary[b]
            contacts = neighbourhood(adj, outside) & a
            for size in range(contacts.bit_count(), best, -1):
                if any(all(not balls[x] & y for x, y in combinations(mark, 2))
                       for mark in combinations(bits(contacts), size)):
                    best = size
                    break
    return best


def check(n, edges, settings, stats, tree=None):
    adj = adjacency(n, edges)
    if tree is None:
        tree = guide(n, edges, 1)
    for limit, budgets in settings:
        size = literal(adj, limit)
        for r in budgets:
            result = obstruction(adj, tree, r, limit, stats)
            assert result == (size > r), (n, edges, limit, r, size)
            stats['cases'] += 1
            stats['positive'] += result


def main():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if code >> j & 1]
            check(n, edges, [(0, (1, 2)), (1, (1,)), (2, (1,))], stats)
    print('all labelled graphs through five vertices', dict(stats))

    stats = Counter()
    rng = Random(19692)
    for n in (6, 7, 8):
        for _ in range(40):
            edges = [e for e in combinations(range(n), 2) if rng.randrange(3) == 0]
            check(n, edges, [(1, (1, 2)), (2, (1,))], stats)
    print('seeded larger graphs', dict(stats))

    # Force a join. Marks on a long path in A have a much shorter route
    # through a shared outside witness. The witness sees B in another child.
    stats = Counter()
    edges = [(v, v+1) for v in range(6)] + [(7, v) for v in (0, 3, 6, 8)]
    adj = adjacency(9, edges)
    path = ()
    for v in reversed(range(6)):
        path = ((1 << 7) | (3 << v), (path,) if path else ())
    tree = (1 << 7, (path, (3 << 7, ())))
    marks = (1, 1 << 3, 1 << 6)
    assert fixed(adj, tree, marks, 2, stats)
    assert not fixed(adj, tree, marks, 3, stats)
    check(9, edges, [(2, (1, 2, 3)), (3, (1, 2))], stats, tree)

    # Two separate B components are insufficient, even when each has
    # closed in a different child of a join. Joining their tips suffices.
    edges = [(0, 1), (1, 2), (0, 3), (2, 4), (3, 5), (4, 6)]
    tree = (7, ((1 | (1 << 3) | (1 << 5), ()), (4 | (1 << 4) | (1 << 6), ())))
    assert not fixed(adjacency(7, edges), tree, (1, 4), 1, stats)
    check(7, edges, [(1, (1,))], stats, tree)
    edges.append((5, 6))
    assert fixed(adjacency(7, edges), guide(7, edges, 1), (1, 4), 1, stats)
    check(7, edges, [(1, (1,))], stats)

    # Long holes alone never give three contacts on one side.
    for n in range(4, 11):
        edges = [(v, (v+1) % n) for v in range(n)]
        assert literal(adjacency(n, edges), 0) <= 2
        check(n, edges, [(0, (2,)), (1, (1, 2))], stats)
    print('shared witness, closed sides and cycles', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
