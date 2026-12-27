"""Check the postorder orientation machine against induced directed graphs.

The machine sees a strict order matrix and an unmarked numerical tape.
The oracle uses the tree, the cover pairs and the graph at each cut.
"""

from collections import Counter
from itertools import combinations, product
from random import Random


def mark(tape):
    banks, nodes = [False], []
    for op in reversed(tape):
        bank = banks.pop() if banks else False
        nodes.append((bank, op))
        if op[0] == 2:
            banks.extend([False, True])
        elif op[0] > 2:
            banks.append(bank)
    return reversed(nodes)


def blocks(k, order, tape):
    """Forward scan. Only the vertex and base colour survive on the stack."""
    vertices = range(len(order))
    rows = [[order[x][y] and not any(order[x][z] and order[z][y] for z in vertices)
             for y in vertices] for x in vertices]

    def edge(x, y):
        return x in vertices and y in vertices and rows[x][y]

    def sends(x, frame):
        return any(edge(x, z) and all(y != z for y, _ in frame) for z in vertices)

    palette = list(product(range(k), (False, True), (False, True)))

    def code(q):
        i, bank, bit = q
        return 4*i + 2*bank + bit

    def paints(f):
        return [(3, code(q), code(f(q))) for q in reversed(palette) if q != f(q)]

    stack = []
    for bank, (tag, i, j) in mark(tape):
        if tag == 0:
            stack.append([])
            out = [(0, code((i, bank, False)), 0)]
        elif tag == 1:
            stack.append([(j, i)])
            out = [(1, code((i, bank, sends(j, stack[-1]))), j)]
        elif tag == 2:
            right = stack.pop() if stack else []
            left = stack.pop() if stack else []
            whole = left + right
            stack.append(whole)
            tokens = [(x, (a, side, sends(x, child)))
                      for side, child in enumerate((left, right)) for x, a in child]
            pairs = [(a, b) for a, b in product(palette, repeat=2)
                     if a[1] != b[1] and any(p == a and q == b and edge(x, y)
                                             for x, p in tokens for y, q in tokens)]
            out = [(2, 0, 0)] + [(4, code(a), code(b)) for a, b in reversed(pairs)]
            out += paints(lambda p: (p[0], p[1], p[2] and any(
                q == p and sends(x, whole) for x, q in tokens)))
            out += paints(lambda p: (p[0], bank, p[2]))
        elif tag == 3:
            old = stack.pop() if stack else []
            stack.append([(x, j if a == i else a) for x, a in old])
            out = paints(lambda p: (j if p[0] == i else p[0], p[1], p[2]))
        else:
            out = []
        yield bank, out, stack


def execute(stack, op, k, directed):
    """Literal clique-width interpreter, independent of the compilation pass."""
    tag, i, j = op
    assert i in range(k)
    if tag < 2:
        stack.append(({j: i} if tag else {}, set()))
    elif tag == 2:
        b, f = stack.pop()
        a, e = stack.pop()
        assert a.keys().isdisjoint(b)
        stack.append((a | b, e | f))
    else:
        assert j in range(k)
        a, e = stack[-1]
        if tag == 3:
            stack[-1] = ({x: j if c == i else c for x, c in a.items()}, e)
        else:
            assert tag == 4 and i != j
            new = {(x, y) for x, y in product(a, repeat=2) if (a[x], a[y]) == (i, j)}
            e.update(new)
            if not directed:
                e.update((y, x) for x, y in new)


def oracle(op, k, bank, frames, covers):
    """Derive each ordered block from the directed graph before the node."""
    tag, i, j = op
    if tag == 0:
        return [(0, 4*i + 2*bank, 0)]
    if tag == 1:
        return [(1, 4*i + 2*bank + any(x == j for x, _ in covers), j)]
    if tag == 3:
        return [(3, 4*i+d, 4*j+d) for d in reversed(range(4)) if i != j]
    if tag == 4:
        return []
    left, right = frames[-2][0], frames[-1][0]
    colors = left | right
    cross = {(colors[x], colors[y]) for x, y in covers
             if (x in left and y in right) or (x in right and y in left)}
    keep = {colors[x] for x, y in covers if x in colors and y not in colors}
    out = [(2, 0, 0)] + [(4, a, b) for a, b in sorted(cross, reverse=True)]
    out += [(3, a, a-1) for a in reversed(range(1, 4*k, 2)) if a not in keep]
    out += [(3, a, a ^ 2) for a in reversed(range(4*k)) if (a >> 1) & 1 != bank]
    return out


def postorder(term, bank=False):
    op, *children = term
    for i, child in enumerate(children):
        yield from postorder(child, bool(i) if op[0] == 2 else bank)
    yield bank, op


def check(term, k, n, lt, covers, stats):
    annotated = list(postorder(term))
    tape = [op for _, op in annotated]
    order = [[(x, y) in lt for y in range(n)] for x in range(n)]
    src, dst = [], []
    emitted = []
    for (side, op), (bank, out, stack) in zip(annotated, blocks(k, order, tape), strict=True):
        assert side == bank
        assert out == oracle(op, k, side, dst, covers)
        execute(src, op, k, False)
        assert [dict(frame) for frame in stack] == [c for c, _ in src]
        for instruction in out:
            execute(dst, instruction, 4*k, True)
        emitted.extend(out)
        base, _ = src[-1]
        colors, edges = dst[-1]
        exposed = {x for x, y in covers if x in base and y not in base}
        assert colors == {x: 4*i + 2*side + (x in exposed) for x, i in base.items()}
        assert edges == {(x, y) for x, y in covers if x in base and y in base}
        stats["split cuts"] += len(set(colors.values())) > len(set(base.values()))
        stats["empty cuts"] += not base
    assert len(src) == len(dst) == 1
    assert src[0][0].keys() == set(range(n))
    assert src[0][1] == covers | {(y, x) for x, y in covers}
    assert dst[0][1] == covers
    assert len(emitted) <= len(tape)*(4*k+1)**2
    assert [(t, x) for t, _, x in emitted if t < 3] == [(t, x) for t, _, x in tape if t < 3]
    stats["tapes"] += 1
    stats["source instructions"] += len(tape)
    stats["emitted instructions"] += len(emitted)
    stats["directed links"] += sum(t == 4 for t, _, _ in emitted)
    stats["dropped links"] += sum(t == 4 for t, _, _ in tape)


def orders(n):
    """All labelled strict orders through four, then the increasing orders on five."""
    vertices = range(n)
    pairs = list(combinations(vertices, 2))
    for digits in product((-1, 0, 1) if n <= 4 else (0, 1), repeat=len(pairs)):
        lt = {p[::d] for p, d in zip(pairs, digits) if d}
        two = {(x, z) for x, y in lt for u, z in lt if y == u}
        if two <= lt:
            yield lt, lt - two


def source(n, covers, rng):
    """Group undirected twins and postpone all links until after all forks."""
    rows = [frozenset(y for y in range(n) if (x, y) in covers or (y, x) in covers)
            for x in range(n)]
    groups = list(dict.fromkeys(rows))
    labels = [groups.index(row) for row in rows]
    spare = len(groups)
    todo = [((3, spare, a), ((1, spare, x),)) for x, a in enumerate(labels)]
    todo.extend([((0, spare, 0),)] * 2)
    rng.shuffle(todo)
    while len(todo) > 1:
        i = rng.randrange(len(todo) - 1)
        todo[i:i+2] = [((2, 0, 0), todo[i], todo[i+1])]
    term, = todo
    for i, j in sorted({(labels[x], labels[y]) for x, y in covers}):
        term = ((4, j, i), ((4, i, j), term))
    return ((3, spare, spare), term), spare+1


def main():
    stats = Counter()
    rng = Random(19647)
    for n, total in enumerate([1, 1, 3, 19, 219, 357]):
        cases = list(orders(n))
        assert len(cases) == total
        for lt, covers in cases:
            term, k = source(n, covers, rng)
            check(term, k, n, lt, covers, stats)

    # The end vertices of a diamond share one label but send different bits.
    left = ((2, 0, 0), ((1, 0, 0),), ((1, 0, 3),))
    right = ((2, 0, 0), ((1, 1, 1),), ((1, 1, 2),))
    covers = {(0, 1), (0, 2), (1, 3), (2, 3)}
    check(((4, 0, 1), ((2, 0, 0), left, right)), 2, 4, covers | {(0, 3)}, covers, stats)

    # Local joins followed by colour reuse, with many transitive shortcuts.
    term = ((1, 0, 0),)
    for x in range(1, 12):
        term = ((4, 0, 1), ((2, 0, 0), term, ((1, 1, x),)))
        term = ((3, 1, 0), ((3, 0, 2), term))
    check(term, 3, 12, set(combinations(range(12), 2)), {(x, x+1) for x in range(11)}, stats)

    # No correctness promise here. Missing lists default to empty. Each
    # instruction adds at most one frame and can introduce at most one row.
    bad = [(2, 0, 0), (3, 9, 1), (17, 0, 0), (1, 8, 7), (0, 2, 0)]
    for k in range(3):
        for tape in product(bad, repeat=3):
            for i, (_, out, stack) in enumerate(blocks(k, [], tape), 1):
                assert len(stack) <= i and sum(map(len, stack)) <= i
                assert len(out) <= (4*k+1)**2
                stats["unrestricted prefixes"] += 1
    print(dict(stats))


if __name__ == "__main__":
    main()
