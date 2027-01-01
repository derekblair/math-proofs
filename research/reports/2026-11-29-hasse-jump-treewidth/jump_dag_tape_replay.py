"""Read a named DAG tape, remove shortcuts and check each emitted block.

The machine uses a flood and lists. A separate interpreter, Warshall
closure and dictionary of semantic profiles check the answers. The small
index tests reuse explicit families and do not run the Lean cost model.
"""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from jump_binary_index_replay import walk
from jump_dag_covers_replay import masks, presentation
from jump_orientation_indices_replay import actual, indices
from jump_orientation_tape_replay import execute, mark
from jump_required_subsets_signed_replay import cover_reduction, direct
from jump_slot_machine_replay import flags


def flatten(term):
    kind, *args = term
    if kind == "empty":
        yield 0, args[0], 0
    elif kind == "leaf":
        yield 1, args[1], args[0]
    elif kind == "fork":
        yield from flatten(args[0])
        yield from flatten(args[1])
        yield 2, 0, 0
    else:
        i, j, child = args
        yield from flatten(child)
        yield (3 if kind == "paint" else 4), i, j


def frames(tape):
    stack = []
    for b, (tag, i, j) in mark(tape):
        r = stack[-1] if stack else []
        l = stack[-2] if len(stack) > 1 else []
        if tag == 0:
            stack.append([])
        elif tag == 1:
            stack.append([(j, i)])
        elif tag == 2:
            stack[-2:] = [l+r]
        elif tag == 3:
            stack[-1:] = [[(x, j if a == i else a) for x, a in r]]
        yield b, tag, i, j, l, r, stack


def read(n, tape, stats):
    arcs = []
    for _, tag, i, j, _, r, _ in frames(tape):
        if tag == 4:
            arcs.extend((x, y) for x, a in r for y, c in r if (a, c) == (i, j))
    stats["repeated arcs"] += len(arcs) - len(set(arcs))
    path = set()
    for y in range(n):
        seen = [y]
        for _ in range(n):
            seen = [u for u in range(n) if any(u == z or (u, z) in arcs for z in seen)]
        path.update((x, y) for x in range(n) if any((x, z) in arcs for z in seen))
    return set(arcs), path


def occupied(n, frame):
    names = [next(i for u, i in frame if u == x) for x in range(n)
             if any(u == x for u, _ in frame)]
    return [i for j, i in enumerate(names) if i not in names[j+1:]]


def blocks(k, n, tape, path):
    """Use only numerical names, the path matrix and stacks of input rows."""
    covers = {(x, y) for x, y in path if not any(
        (x, z) in path and (z, y) in path for z in range(n))}

    def name(rows, bank, x, i):
        bits = [any(c == j and ((y, x) if back else (x, y)) in path for y, c in rows)
                for back in (False, True) for j in range(k)]
        value = 0
        for d in reversed(bits):
            value = min(4**k, d + 2*value)
        return 3*(i+k*value)+bank

    def decorate(rows, bank):
        return [(x, name(rows, bank, x, i)) for x, i in rows]

    for b, tag, i, j, l, r, stack in frames(tape):
        out = []
        if tag < 2:
            out = [(tag, name(stack[-1], 1+b, j, i), j)]
        if tag in (2, 3):
            if tag == 2:
                old = decorate(l, 1) + decorate(r, 2)
                ks = occupied(n, old)
                pairs = [(a, c) for a, c in product(ks, repeat=2) if a % 3 != c % 3
                         and any((u, v) == (a, c) and (x, y) in covers
                                 for x, u in old for y, v in old)]
                out = [(2, 0, 0)] + [(4, a, c) for a, c in reversed(pairs)]
            else:
                old = decorate(r, 1+b)
            spare = decorate(stack[-1], 0)
            for a in reversed(occupied(n, old)):
                witness = next(x for x, c in old if c == a)
                dest = next(c for x, c in spare if x == witness)
                out.append((3, a, dest))
            out.extend((3, a, a+1+b) for a in reversed(occupied(n, spare)))
        yield b, out, stack


def oracle(op, k, bank, base, dst, path, covers):
    """Last-use order and the destination of every old class, from the tree state."""
    tag, i, j = op
    goal = {}
    for x, c in base.items():
        up, down = masks(x, base, path)
        v = sum(1 << d for d in up) + sum(1 << (d+k) for d in down)
        goal[x] = 3*(c+k*v)+1+bank
    if tag < 2:
        return [(tag, 3*i+1+bank, j)], goal
    if tag == 4:
        return [], goal
    old = dst[-1][0].copy()
    out = []
    if tag == 2:
        old.update(dst[-2][0])
        out.append((2, 0, 0))

    def last_first(names):
        return list(dict.fromkeys(names[x] for x in sorted(names, reverse=True)))

    keys = last_first(old)
    if tag == 2:
        pairs = {(old[x], old[y]) for x, y in covers
                 if x in old and y in old and (x in dst[-1][0]) != (y in dst[-1][0])}
        out.extend((4, a, c) for a, c in product(keys, repeat=2) if (a, c) in pairs)
    for a in keys:
        dest, = {goal[x] for x in old if old[x] == a}
        out.append((3, a, dest-1-bank))
    out.extend((3, c-1-bank, c) for c in last_first(goal))
    return out, goal


def check(k, n, tape, graph, stats):
    arcs, path = read(n, tape, stats)
    assert arcs == graph
    reference = set(graph)
    for z in range(n):
        reference |= {(x, y) for x, w in reference for u, y in reference if w == z == u}
    assert reference == path
    stats["tapes read"] += 1
    if any(x == y for x, y in path):
        stats["cycles"] += 1
        return None
    covers = set(cover_reduction(n, graph))
    p = 3*k*4**k
    src, dst, result = [], [], []
    for op, (bank, block, stack) in zip(tape, blocks(k, n, tape, path), strict=True):
        execute(src, op, k, True)
        assert [dict(us) for us in stack] == [d for d, _ in src]
        base = src[-1][0]
        expected, colors = oracle(op, k, bank, base, dst, path, covers)
        assert expected == block
        for step in block:
            execute(dst, step, p, True)
        assert dst[-1] == (colors, {(x, y) for x, y in covers if x in base and y in base})
        result.extend(block)
        stats["split frames"] += len(set(colors.values())) > len(set(base.values()))
        stats["blocks"] += 1
    assert len(src) == len(dst) == 1 and src[0][1] == arcs and dst[0][1] == covers
    assert src[0][0].keys() == set(range(n))
    assert len(result) <= len(tape)*(1+min(n, p))**2
    assert [(t, x) for t, _, x in tape if t < 3] == [(t, x) for t, _, x in result if t < 3]
    stats["DAGs"] += 1
    stats["shortcuts"] += len(arcs - covers)
    stats["emitted"] += len(result)
    return path, dst[0][1], result


def rerank(n, graph, path, lists, stats):
    """Rank a previous presentation's lists using the current input arcs."""
    extensions = [w for w in permutations(range(n))
                  if all(w.index(x) < w.index(y) for x, y in graph)]
    best = max(len(actual(path, w)) for w in extensions)
    winners = {w for w in extensions if len(actual(path, w)) == best}
    words = {flags(n, actual(path, w)) for w in winners}
    assert len(words) == len(lists) and set(lists) <= winners

    def count(prefix):
        return sum(w[:len(prefix)] == prefix for w in words)

    for i, w in enumerate(lists):
        bits = flags(n, actual(path, w))
        assert walk(2*n, count, bits, True, True, stats) == (bits, i)
    stats["alternate presentations"] += 1


def main():
    rng, stats, cursor = Random(19648), Counter(), Counter()
    alternate = Counter()
    seen = {}
    for n in range(6):
        pairs = list(permutations(range(n), 2) if n <= 4 else combinations(range(n), 2))
        for bits in product((0, 1), repeat=len(pairs)):
            graph = {p for p, b in zip(pairs, bits) if b}
            xs = list(range(n))
            rng.shuffle(xs)
            term, _ = presentation(xs, graph, rng)
            tape = list(flatten(term))
            answer = check(max(1, n), n, tape, graph, stats)
            if answer is None:
                continue
            path, covers, _ = answer
            hist = direct(n, graph)
            assert hist == direct(n, covers)
            key = n, frozenset(path)
            lists = indices(n, path, covers, max(hist), 2*n+3 if key in seen else 0, cursor)
            if key in seen:
                rerank(n, graph, path, seen[key][1], alternate)
            assert seen.setdefault(key, (hist, lists)) == (hist, lists)
    assert len(seen) == 600 and stats["DAGs"] == 1597 and stats["cycles"] == 3593
    assert alternate["alternate presentations"] == stats["DAGs"] - len(seen)
    assert stats["shortcuts"] and stats["split frames"] and stats["repeated arcs"]
    print(dict(sorted(stats.items())))
    print(len(seen), "numbered orders", dict(sorted(cursor.items())))
    print("reranking", dict(sorted(alternate.items())))

    # A two-colour tournament stresses the carrier bound, last occurrences
    # and genuine label reuse. The last vertex shares its colour with all others.
    large = Counter()
    tape = [(1, 0, 0)]
    for x in range(1, 24):
        tape.extend([(1, 1, x), (2, 0, 0), (4, 0, 1), (3, 1, 0)])
    _, covers, result = check(2, 24, tape, set(combinations(range(24), 2)), large)
    assert covers == {(x, x+1) for x in range(23)}
    assert len(result) == 405
    print("24 vertices", dict(sorted(large.items())))

    # A delayed link reaches the two ends through a vertex outside the left cut.
    chain = [(1, 0, 0), (1, 2, 2), (2, 0, 0), (1, 1, 1), (2, 0, 0),
             (4, 0, 2), (4, 0, 1), (4, 1, 2)]
    _, _, out = check(3, 3, chain, {(0, 1), (1, 2), (0, 2)}, Counter())
    print("delayed chain", len(out), [op for op in out if op[0] == 4])
    print("empty", check(1, 0, [(0, 0, 0)], set(), Counter())[2])


if __name__ == "__main__":
    main()
