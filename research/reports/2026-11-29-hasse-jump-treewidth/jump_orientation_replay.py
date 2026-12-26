"""Replay the four-palette construction on actual unary/binary expressions.

All increasing DAGs through five vertices supply directed presentations.
The distinct Hasse graphs also get undirected expressions with delayed and
repeated links. Independently read back every emitted elementary instruction.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

from jump_required_subsets_signed_replay import cover_reduction, rank_choices


def evaluate(term, names, directed, cuts=None):
    op, *args = term
    if op == "empty":
        assert args[0] in names
        colors, edges, size = {}, set(), 1
    elif op == "leaf":
        x, i = args
        assert i in names
        colors, edges, size = {x: i}, set(), 1
    elif op == "fork":
        a, e, i = evaluate(args[0], names, directed, cuts)
        b, f, j = evaluate(args[1], names, directed, cuts)
        assert a.keys().isdisjoint(b)
        colors, edges, size = a | b, e | f, i + j + 1
    else:
        i, j, child = args
        assert i in names and j in names
        colors, edges, size = evaluate(child, names, directed, cuts)
        size += 1
        if op == "paint":
            colors = {x: j if c == i else c for x, c in colors.items()}
        else:
            assert op == "link" and i != j
            new = {(x, y) for x in colors if colors[x] == i
                   for y in colors if colors[y] == j}
            edges |= new
            if not directed:
                edges |= {(y, x) for x, y in new}
    if cuts is not None:
        cuts.append(colors)
    return colors, edges, size


def repaint(t, mapping):
    assert all(mapping[mapping[i]] == mapping[i] for i in mapping)
    for i, j in reversed(list(mapping.items())):
        if i != j:
            t = "paint", i, j, t
    return t


def convert(t, arcs, names, side, stats):
    def sends(x, vertices):
        return any(u == x and v not in vertices for u, v in arcs)

    op, *args = t
    if op == "empty":
        return ("empty", (args[0], side, False)), {}
    if op == "leaf":
        x, i = args
        label = i, side, sends(x, {x})
        return ("leaf", x, label), {x: label}
    if op in ("link", "paint"):
        i, j, child = args
        u, colors = convert(child, arcs, names, side, stats)
        if op == "link":
            return u, colors
        rename = {(a, b, c): (j if a == i else a, b, c) for a, b, c in names}
        return repaint(u, rename), {x: rename[q] for x, q in colors.items()}

    l, a = convert(args[0], arcs, names, False, stats)
    r, b = convert(args[1], arcs, names, True, stats)
    u, colors = ("fork", l, r), a | b
    pairs = {(colors[x], colors[y]) for x, y in arcs
             if (x in a and y in b) or (x in b and y in a)}
    for i, j in sorted(pairs, reverse=True):
        assert i[1] != j[1]
        u = "link", i, j, u
    stats["rectangles"] += len(pairs)
    keep = {q for x, q in colors.items() if sends(x, colors)}
    lower = {q: (*q[:2], q[2] and q in keep) for q in names}
    shift = {q: (q[0], side, q[2]) for q in names}
    updated = {x: shift[lower[q]] for x, q in colors.items()}
    stats["cleared"] += sum(lower[q] != q for q in set(colors.values()))
    stats["splits"] += len(set(updated.values())) - len({q[0] for q in updated.values()})
    assert all(updated[x][2] == sends(x, colors) for x in colors)
    return repaint(repaint(u, lower), shift), updated


def source(n, edges, directed, rng, linear):
    """Merge global twins. All edges can be deferred until after the last union."""
    def row(x):
        return tuple(((x, y) in edges, (y, x) in edges) if directed else
                     ((x, y) in edges or (y, x) in edges) for y in range(n))

    rows = list(dict.fromkeys(row(x) for x in range(n)))
    label = {x: rows.index(row(x)) for x in range(n)}
    spare = len(rows)
    todo = [("paint", spare, label[x], ("leaf", x, spare)) for x in range(n)]
    if not todo:
        return ("empty", 0), 1
    rng.shuffle(todo)
    while len(todo) > 1:
        i = 0 if linear else rng.randrange(len(todo) - 1)
        todo[i:i + 2] = [("fork", todo[i], todo[i + 1])]
    t, = todo
    for i, j in sorted({(label[x], label[y]) for x, y in edges}):
        t = "link", i, j, ("link", i, j, t)
    return ("paint", spare, spare, t), spare + 1


def feasible(n, edges):
    """Form a set of subsets, erasing the multiplicity of realizing orders."""
    result = set()
    for word in permutations(range(n)):
        if all(word.index(x) < word.index(y) for x, y in edges):
            bumps = tuple(e for e in zip(word, word[1:]) if e in edges)
            for k in range(len(bumps) + 1):
                result.update(frozenset(p) for p in combinations(bumps, k))
    return result


def check_ports(cuts, selections, stats):
    for colors in cuts:
        for chosen in selections:
            for flip in (False, True):
                ports = [colors[x] for e in chosen for x, y in [e[::-1] if flip else e]
                         if x in colors and y not in colors]
                assert len(set(ports)) == len(ports)
                stats["port checks"] += 1


def annotation(t, chosen):
    op, *args = t
    if op == "empty":
        return {}, ()
    if op == "leaf":
        x, i = args
        return {x: i}, (any(y == x for _, y in chosen), any(y == x for y, _ in chosen))
    if op in ("paint", "link"):
        i, j, child = args
        colors, bits = annotation(child, chosen)
        if op == "paint":
            colors = {x: j if q == i else q for x, q in colors.items()}
        return colors, bits
    a, left = annotation(args[0], chosen)
    b, right = annotation(args[1], chosen)
    lr = frozenset((a[x], b[y]) for x, y in chosen if x in a and y in b)
    rl = frozenset((b[x], a[y]) for x, y in chosen if x in b and y in a)
    return a | b, (left, right, lr, rl)


def check_directed(term, names, arcs, family, stats):
    cuts = []
    c, actual, size = evaluate(term, names, True, cuts)
    assert actual == arcs
    check_ports(cuts, family, stats)
    signatures = {annotation(term, s)[1] for s in family}
    assert len(signatures) == len(family)
    stats["annotations"] += len(family)
    return c, size


def pack(signature, index):
    """Read the questions in postorder, including unoccupied label pairs."""
    if not signature:
        return 0, 0
    if len(signature) == 2:
        return (2*signature[0] + signature[1], 2)
    left, right, lr, rl = signature
    a, m = pack(left, index)
    b, n = pack(right, index)
    a = (a << n) | b
    k = len(index)
    for pairs in (lr, rl):
        a <<= k*k
        for i, j in pairs:
            a |= 1 << (k*k - 1 - index[i]*k - index[j])
    return a, m + n + 2*k*k


@lru_cache(maxsize=1)
def signed(n, covers):
    masses = Counter()
    for ranks, _, _, size in rank_choices(n, covers):
        chosen = frozenset((x, y) for x, y in covers if ranks[x] == ranks[y])
        masses[chosen] += (-1)**(n + size + len(set(ranks)))
    return masses


def check_indices(term, names, covers, family, n, stats):
    masses = signed(n, tuple(sorted(covers)))
    assert dict(masses) == dict.fromkeys(family, 1)
    index = {q: i for i, q in enumerate(names)}
    values = {}
    for chosen in family:
        value, width = pack(annotation(term, chosen)[1], index)
        assert width == 2*n + 2*max(0, n-1)*len(names)**2
        assert value not in values
        values[value] = chosen

    # Each query counts the zero branch by an interval in the fixed-width
    # words. Only the reference answers use sorted order.
    weights = {e: (-2**101, 0, 2**107+1)[i % 3] for i, e in enumerate(sorted(covers))}
    for w in (dict.fromkeys(covers, 1), weights):
        scores = {s: sum(w[e] for e in s) for s in family}
        level = max(scores.values())
        winners = {v: masses[s] for v, s in values.items() if scores[s] == level}
        for i, expected in enumerate(sorted(winners)):
            word = rank = 0
            residual = i
            for j in reversed(range(width)):
                mid = word + (1 << j)
                zeros = sum(m for v, m in winners.items() if word <= v < mid)
                if expected & (1 << j):
                    rank += zeros
                if residual >= zeros:
                    residual -= zeros
                    word = mid
            assert (word, rank, residual) == (expected, i, 0)
            stats["indexed"] += 1
            stats["prefix queries"] += width


def check_conversion(t, k, arcs, family, stats):
    base, undirected, size = evaluate(t, range(k), False)
    assert undirected == arcs | {(y, x) for x, y in arcs}
    names = list(product(range(k), (False, True), (False, True)))
    u, target = convert(t, arcs, names, False, stats)
    colors, length = check_directed(u, names, arcs, family, stats)
    assert colors == target == {x: (i, False, False) for x, i in base.items()}
    assert length <= size * (4*k + 1)**2
    check_indices(u, names, arcs, family, len(base), stats)
    stats["conversions"] += 1
    stats["instructions"] += length


def main():
    rng = Random(19626)
    stats = Counter()
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        seen = {}
        for mask in product((False, True), repeat=len(pairs)):
            arcs = {e for e, b in zip(pairs, mask) if b}
            covers = frozenset(cover_reduction(n, arcs))
            if covers not in seen:
                seen[covers] = feasible(n, covers)
                for linear in (False, True):
                    t, k = source(n, covers, False, rng, linear)
                    check_conversion(t, k, covers, seen[covers], stats)
            d, k = source(n, arcs, True, rng, False)
            check_directed(d, range(k), arcs, seen[covers], stats)
            stats["directed"] += 1
            stats["redundant"] += int(arcs != covers)
        stats["orders"] += len(seen)

    # Both profiles of label 0 appear at the left cut of a two-label diamond.
    left = "fork", ("leaf", 0, 0), ("leaf", 3, 0)
    right = "fork", ("leaf", 1, 1), ("leaf", 2, 1)
    t = "paint", 1, 0, ("link", 0, 1, ("fork", left, right))
    arcs = {(0, 1), (0, 2), (1, 3), (2, 3)}
    before = stats["splits"]
    check_conversion(t, 2, arcs, feasible(4, arcs), stats)
    assert stats["splits"] > before
    print(dict(stats))


if __name__ == "__main__":
    main()
