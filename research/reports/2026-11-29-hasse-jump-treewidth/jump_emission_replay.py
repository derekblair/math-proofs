"""Compare postorder emission to weak-order scans, then query literal winners.

The two compilers share the numerical targets, including their order.
The reference uses dense orders and integer scores. The log uses only the
routed bits, binary targets, sign and magnitude fields, and bag positions.
Also run it directly on the automatic traversal's output.
"""

from collections import Counter
from functools import cache
from itertools import product
from random import Random

from jump_automatic_replay import probe
from jump_binary_index_replay import round_trip, scan
from jump_prefix_replay import extensions
from jump_prefix_template_replay import evaluate, specialize
from jump_rank_tables_replay import direct, pair, schedule, targets
from jump_separator_program_replay import emit, joins, tips
from jump_target_trace_replay import equal, instances, trace, value, word


def reference(tree, weights, rng):
    """Recursive emitter, with shuffled target order and tail-first writes."""
    sheets, lines, masks = [], [], []

    def visit(node):
        bag, edges, children = node
        vertices = set(bag)
        if children:
            a, left = visit(children[0])
            b, right = visit(children[1])
            vertices.update(a, b)
            terms = joins(bag, children, left, right)
        else:
            terms = tips(bag, edges, weights, ())
        keys = list(targets(tuple(sorted(vertices)), bag, edges,
                            tuple(max(0, weights[e]) for e in edges)))
        rng.shuffle(keys)
        groups = {key: [] for key in keys}
        for key, term in terms:
            if key in groups:
                groups[key].append(term)
        sheet = not children, set() if children else set(edges), bag, dict(keys)
        sheets.append(sheet)
        names = {}
        for key in reversed(keys):
            names[key] = emit(lines, groups[key])
            emit(lines, [(0, names[key])])
            g = dict(zip(bag, key[0][0]))
            masks.extend([() if children else (edges, g), ()])
        return vertices, {k: names[k] for k in keys}

    _, root = visit(tree)
    top = max(z for _, z in root)
    flags = [(len(lines)+1-i, z == top) for (_, z), i in root.items()]
    return sheets, lines, masks, flags


def attach(bag, child, packet, key):
    (g, ins, outs), total, power = packet
    (h, head, tail), score = key
    shared = [x for x in bag if x in child]

    def project(names, levels):
        seq = [levels[names.index(x)] for x in shared]
        return [sum(a <= b for a in seq) for b in seq]

    pins = project(bag, g)
    if pins != project(child, h):
        return None
    head = head.intersection(shared)
    tail = tail.intersection(shared)
    if ins & head or outs & tail:
        return None
    state = g, ins | head, outs | tail
    return state, scan(total, score)[0], power + len(set(pins))


def fork_line(bag, left, right, target, stats):
    (g, _, _), _ = target
    start = (g, frozenset(), frozenset()), (), len(set(g))
    terms = []
    for x, i in left[1]:
        u = attach(bag, left[0], start, x)
        if u is None:
            continue
        for y, j in right[1]:
            v = attach(bag, right[0], u, y)
            if v is not None and v[0] == target[0] and equal(v[1], target[1]):
                terms.append(((), i + v[2] % 2, j))
                stats["negative fork products"] += v[2] % 2
    stats["fork products"] += len(terms)
    return terms


def leaf_line(bag, mask, fields, target, stats):
    levels = dict(zip(bag, target[0][0]))
    allow, count, ok = [], 0, True
    for ((x, y), (negative, mag)), routed in zip(fields, mask, strict=True):
        tie = routed and levels[x] == levels[y]
        allow.append((not tie, not routed or tie))
        count += tie
        if tie and negative:
            zero = equal(mag, ())
            stats["tied negative zero" if zero else "tied strictly negative"] += 1
            ok &= zero
    if not ok:
        stats["rejected tips"] += 1
        return []
    return [(tuple(allow), 1 - (len(set(levels.values())) + count) % 2, 1)]


def compile_log(sheets, fields, weights, stats):
    stack, log, base = [], [], 0
    for tip, edges, bag, table in sheets:
        t = [(s, word(z, j % 5)) for j, (s, z) in enumerate(table.items())]
        named = [(r, base + 2*(len(t)-j-1) + 2) for j, r in enumerate(t)]
        mask = tuple(e in edges for e, _ in fields) if tip else ()
        right, left = (None, None) if tip else (stack.pop(), stack.pop())
        log.append((bag, named, mask, left, right))
        stack.append((bag, named))
        base += 2*len(t)
        stats["tips" if tip else "joins"] += 1
    assert len(stack) == 1
    # Materialize each block without access to any earlier instruction.
    lines = []
    for bag, named, mask, left, right in log:
        for target, address in reversed(named):
            terms = (leaf_line(bag, mask, fields, target, stats) if left is None else
                     fork_line(bag, left, right, target, stats))
            assert len(lines) == address-2
            assert all(0 <= i < address and 0 <= j < address for _, i, j in terms)
            lines.append([(m, (address-1-i, address-1-j)) for m, i, j in terms])
            lines.append([((), (address, 0))])
            stats["empty sums"] += not terms
    assert len(lines) == base
    root = stack[0][1]
    top = max(value(r[1]) for r, _ in root)
    flags = [(2*j+1, value(r[1]) == top) for j, (r, _) in enumerate(root)]
    stats["instructions"] += len(lines)
    return tuple((True, e in weights) for e, _ in fields), lines, flags


def compare(data, positions, lines, masks, flags, stats):
    assert data[2] == flags
    for got, terms, test in zip(data[1], lines, masks, strict=True):
        assert [p for _, p in got] == terms
        if test and terms:
            edges, g = test
            guard = tuple((g[x] != g[y], g[x] == g[y]) if (x, y) in edges
                          else (True, True) for x, y in positions)
            assert got == [(guard, terms[0])]
        else:
            assert all(not m for m, _ in got)
        stats["reference lines"] += 1


def check(n, weights, positions, family, data, stats, cursor, walk):
    scores = {s: sum(weights[e] for e in s) for s in family}
    top = max(scores.values())
    wins = sorted(tuple(e in s for e in positions) for s in family if scores[s] == top)
    # evaluate checks every reduced cell against its signed integer counterpart.
    # Size the concrete plan independently of the values of its coefficients.
    bound = n + 5 + sum(i+5 for i, _ in data[2]) + sum(
        2 + sum(i+j+4 for _, (i, j) in line) for line in data[1])

    @cache
    def count(prefix):
        lines, flags = specialize(data, prefix)
        answer = evaluate(n, lines, flags, bound, stats)
        assert answer == sum(w[:len(prefix)] == prefix for w in wins)
        stats["prefixes"] += 1
        stats["zero replies"] += answer == 0
        return answer

    count(())
    if n:
        count((True,))
    for e in weights:
        j = positions.index(e)
        for bit in (False, True):
            count(wins[0][:j] + (bit,))
    if walk:
        for i, w in enumerate(wins):
            round_trip(w, i, count, cursor)
    else:
        count(wins[-1])
    count.cache_clear()


def main():
    rng = Random(19638)
    stats, cursor = Counter(), Counter()
    for n, edges in instances():
        stats["orders"] += 1
        positions = tuple(product(range(n), repeat=2))
        if n > 7:  # These inputs are directed paths in either orientation.
            assert len(edges) == n-1 and all(abs(x-y) == 1 for x, y in edges)
            bumps = [(True,)*len(edges)]
        else:
            bumps = extensions(n, edges)
        family = {frozenset(e for e, b in zip(edges, bits) if b)
                  for row in bumps
                  for bits in product(*((False, True) if b else (False,) for b in row))}
        graph = set(edges) | {(v, u) for u, v in edges}
        guess = next(i for i in range(n+1) if probe(n, graph, i)[0])
        if n <= 5:
            tree = schedule(set(range(n)), edges, set(), rng)
        m = len(edges)
        mixed = tuple((-2**101, 0, 2**107+1)[j % 3] for j in range(m))
        for raw in ((1,)*m, (0,)*m, (-1,)*m, mixed):
            w = dict(zip(edges, raw))
            fields = [(e, (w.get(e, 0) <= 0, word(abs(w.get(e, 0)), j % 4 + 1)))
                      for j, e in enumerate(positions)]
            if n <= 5:
                sheets, lines, masks, flags = reference(tree, w, rng)
                data = compile_log(sheets, fields, w, stats)
                compare(data, positions, lines, masks, flags, stats)
                check(n, w, positions, family, data, stats, cursor, True)
                stats["shuffled"] += 1
            clipped = {e: max(0, v) for e, v in w.items()}
            sheets, _ = trace(n, graph, guess+1, clipped, Counter())
            data = compile_log(sheets, fields, w, stats)
            check(n, w, positions, family, data, stats, cursor, False)
            stats["automatic"] += 1
            targets.cache_clear()
            direct.cache_clear()
        pair.cache_clear()
    assert (stats["orders"], stats["shuffled"], stats["automatic"]) == (415, 1632, 1660)
    assert stats["tied negative zero"] and stats["rejected tips"] and stats["negative fork products"]
    print("emission", dict(sorted(stats.items())))
    print("cursor", dict(sorted(cursor.items())))


if __name__ == "__main__":
    main()
