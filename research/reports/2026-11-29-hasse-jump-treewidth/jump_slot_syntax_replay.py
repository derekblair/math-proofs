"""Generate anonymous postorder expressions and index using their histograms."""

from collections import Counter
from functools import lru_cache
from itertools import product

from jump_automatic_replay import closure, realize
from jump_binary_index_replay import round_trip
from jump_extrema_program_replay import examples
from jump_extrema_tables_replay import coefficients, solve
from jump_orientation_replay import evaluate, feasible
from jump_required_subsets_signed_replay import cover_reduction, direct
from jump_slot_leaves_replay import expansion
from jump_slot_machine_replay import flags, machine
from jump_slot_packed_replay import packed


def postorder(term):
    op, *args = term
    if op == "empty":
        yield 0, args[0], 0
    elif op == "leaf":
        x, i = args
        yield 1, i, x
    elif op == "fork":
        for child in args:
            yield from postorder(child)
        yield 2, 0, 0
    else:
        i, j, child = args
        yield from postorder(child)
        yield {"paint": 3, "link": 4}[op], i, j


def decorate(code, k, word, a, b):
    """Read the vertex name before erasing it. Retire each new leaf immediately."""
    for tag, i, x in code:
        if tag != 1:
            yield tag, i, x
            continue
        yield 1, i, 0
        for d in (1, 0):
            pos = 2*x+d
            copies = (a, b)[word[pos]] if pos < len(word) else 0
            for _ in range(copies):
                yield 1, k, 0
                yield 2, 0, 0
                yield (4, i, k) if d else (4, k, i)
                yield 3, k, k+1


def parse(code):
    """A stack reader assigns consecutive fresh names in order of occurrence."""
    stack = []
    fresh = 0
    for tag, i, j in code:
        if tag == 0:
            assert j == 0
            stack.append(("empty", i))
        elif tag == 1:
            assert j == 0
            stack.append(("leaf", fresh, i))
            fresh += 1
        elif tag == 2:
            assert i == j == 0
            right, left = stack.pop(), stack.pop()
            stack.append(("fork", left, right))
        else:
            stack.append(({3: "paint", 4: "link"}[tag], i, j, stack.pop()))
    term, = stack
    return term


def suppress(code, k):
    """Scan right to left. A row-major mask records links above this node."""
    stack = [(False,)*(k*k)]
    kept = []
    for op in reversed(code):
        tag, i, j = op
        mask = stack.pop()
        if tag == 2:
            stack.extend((mask, mask))
        elif tag == 3:
            rename = [j if c == i else c for c in range(k)]
            stack.append(tuple(mask[k*x+y] for x in rename for y in rename))
        elif tag == 4:
            pos = k*i+j
            stack.append(mask[:pos] + (True,) + mask[pos+1:])
            if mask[pos]:
                continue
        else:
            assert tag in (0, 1)
        kept.append(op)
    assert not stack
    return tuple(reversed(kept))


def read_links(code, k, stats, clean):
    """Forward evaluation on actual vertices, with no future masks."""
    stack = []
    fresh = 0
    for tag, i, j in code:
        if tag == 0:
            stack.append(({}, set()))
        elif tag == 1:
            stack.append(({fresh: i}, set()))
            fresh += 1
        elif tag == 2:
            right, other = stack.pop()
            left, edges = stack.pop()
            stack.append((left | right, edges | other))
        elif tag == 3:
            colors, edges = stack.pop()
            stack.append(({v: j if c == i else c for v, c in colors.items()}, edges))
        else:
            assert tag == 4 and i != j
            colors, edges = stack[-1]
            src = [v for v, c in colors.items() if c == i]
            dst = [v for v, c in colors.items() if c == j]
            rectangle = set(product(src, dst))
            if clean:
                assert edges.isdisjoint(rectangle)
                stats["retained links"] += 1
                stats["empty rectangles"] += not rectangle
                both = {k-2, k-1}
                stats["both spare colours"] += both.issubset(colors.values())
                stats["neither spare colour"] += both.isdisjoint(colors.values())
            else:
                stats["original links"] += 1
                stats["original empty rectangles"] += not rectangle
                stats["partial overlaps"] += bool(edges & rectangle and rectangle - edges)
            edges.update(rectangle)
    graph, = stack
    return graph


def expected_graph(colors, edges, retired, marks, a, b):
    """Relabel the source graph using the leaf order of the nested expression."""
    labels, rename, arcs = {}, {}, set()
    for x, color in colors.items():
        center = rename[x] = len(labels)
        labels[center] = color
        for out in (True, False):
            if (x, out) in marks:
                for _ in range(b if marks[x, out] else a):
                    leaf = len(labels)
                    labels[leaf] = retired
                    arcs.add((center, leaf) if out else (leaf, center))
    arcs.update((rename[x], rename[y]) for x, y in edges)
    return labels, arcs


def histogram(size, edges):
    """Use only the decoded graph. Strip one layer of degree-one vertices."""
    deg = Counter(x for arc in edges for x in arc)
    # On an isolated edge retain the smaller endpoint to avoid deleting both.
    leaves = {x for e in edges for x, y in (e, e[::-1])
              if deg[x] == 1 and (deg[y] > 1 or y < x)}
    core = [x for x in range(size) if x not in leaves]
    assert len(core) <= 4
    index = {x: i for i, x in enumerate(core)}
    counts = [0]*(2*len(core))
    arcs = set()
    for x, y in edges:
        if x in leaves:
            counts[2*index[y]] += 1
        elif y in leaves:
            counts[2*index[x]+1] += 1
        else:
            arcs.add((index[x], index[y]))
    family = feasible(len(core), arcs)
    words = {flags(len(core), s): s for s in family}
    assert len(words) == len(family)
    return expansion(words, counts)


def check(term, k, stats):
    colors, edges, length = evaluate(term, range(k), True)
    n = len(colors)
    assert set(colors) == set(range(n)) and set(cover_reduction(n, edges)) == edges
    code = tuple(postorder(term))
    assert len(code) == length
    stats["expressions"] += 1
    stats["permuted"] += list(colors) != list(range(n))
    family = feasible(n, edges)
    words = {flags(n, s): s for s in family}
    assert len(words) == len(family)
    unconditioned = Counter(map(len, family))
    anonymous = tuple((tag, i, 0 if tag == 1 else j) for tag, i, j in code)

    @lru_cache(maxsize=512)
    def count(size, arcs):
        result = histogram(size, arcs)
        stats["graph evaluations"] += 1
        if size <= 6:
            assert result == direct(size, arcs)
            stats["literal checks"] += 1
        return result

    replies = {}
    slots = tuple(product(range(n), (False, True)))

    def query(word):
        prefix = word[:2*n]
        u, v = prefix.count(False), prefix.count(True)
        marks = dict(zip(slots, word))
        assert len(marks) == u+v

        @lru_cache(maxsize=None)
        def sample(a, b):
            size = n+u*a+v*b
            tape = tuple(decorate(code, k, word, a, b))
            assert len(tape) == length+4*(size-n)
            tree = parse(tape)
            labels, arcs, nodes = evaluate(tree, range(k+2), True)
            assert nodes == len(tape) and len(labels) == size
            assert (labels, arcs) == expected_graph(colors, edges, k+1, marks, a, b)
            short = suppress(tape, k+2)
            assert read_links(tape, k+2, stats, False) == (labels, arcs)
            assert read_links(short, k+2, stats, True) == (labels, arcs)
            assert suppress(short, k+2) == short
            assert tuple(op for op in tape if op[0] != 4) == tuple(op for op in short if op[0] != 4)
            stats["shortened tapes"] += len(short) < nodes
            stats["suppressed links"] += nodes-len(short)
            stats["tapes"] += 1
            stats["nodes"] += nodes
            stats["max vertices"] = max(stats["max vertices"], size)
            stats["max nodes"] = max(stats["max nodes"], nodes)
            result = count(size, frozenset(arcs))
            if size <= 4:
                live, actual, rows = solve(tree, lambda _i, _j: False)
                assert (live, actual) == (labels, arcs)
                assert coefficients(size, rows) == result
                assert solve(parse(short), lambda _i, _j: False) == (live, actual, rows)
                stats["signed checks"] += 1
            return result

        result = packed(n, u, v, sample, stats)
        assert sample.cache_info().currsize == (u+1)*(v+1)
        # The zero-copy corner gives the global optimum even if the
        # current prefix has no completions or rules out all optima.
        assert tuple(decorate(code, k, word, 0, 0)) == anonymous
        assert sample(0, 0) == unconditioned
        stats["corners"] += 1
        stats["lost optimum"] += max(sample(0, 0)) > max(result, default=-1)
        assert result == Counter(len(s) for w, s in words.items() if w[:len(prefix)] == prefix)
        return result

    for length_bits in range(2*n+1):
        for prefix in product((False, True), repeat=length_bits):
            replies[prefix] = query(prefix)
            stats["prefixes"] += 1
    best = max(replies[()])
    assert best == max(map(len, family))
    order = closure(n, edges)
    for j in range(n+1):
        group = sorted(w for w, s in words.items() if len(s) == j)
        for index, w in enumerate(group):
            round_trip(w, index, lambda p: replies[p].get(j, 0), stats)
            assert query(w+(True, False)) == replies[w]
            stats["long words"] += 1
            if j == best:
                square = list(machine(n, order, w))[-1]
                chosen = {divmod(i, n) for i, bit in enumerate(square) if bit}
                assert chosen == words[w]
                vertices = realize(n, order, edges, chosen)
                assert sorted(vertices) == list(range(n))
                assert all(vertices.index(x) < vertices.index(y) for x, y in order)
                assert set(zip(vertices, vertices[1:])) & order == chosen
                stats["optimal lists"] += 1


def main():
    # Both endpoints change colour before the later link. The last link
    # adds a fresh edge as well as the one supplied by the earlier link.
    start = ((1, 2, 0), (1, 3, 0), (2, 0, 0))
    end = ((3, 2, 0), (3, 3, 1), (1, 1, 0), (2, 0, 0), (4, 0, 1))
    assert suppress(start + ((4, 2, 3),) + end, 4) == start + end
    # The mask also suppresses an earlier duplicate on an absent colour.
    absent = ((0, 1, 0), (4, 0, 1))
    assert suppress(absent + ((4, 0, 1),), 2) == absent
    stats = Counter()
    for term in examples():
        check(term, 3, stats)
    # Vertex order differs from the order of the leaves. The middle vertex
    # has both slot directions active. An empty child tests stack boundaries.
    edge = "link", 0, 1, ("fork", ("leaf", 2, 0), ("leaf", 0, 1))
    old = "paint", 0, 3, ("fork", ("empty", 0), edge)
    path = "link", 1, 2, ("fork", ("leaf", 1, 2), old)
    check(path, 4, stats)
    check(("fork", ("leaf", 1, 0), ("leaf", 0, 0)), 1, stats)
    assert stats["tapes"] == stats["cells"]
    assert stats["original links"] == stats["retained links"] + stats["suppressed links"]
    assert stats["original empty rectangles"] == stats["empty rectangles"]
    assert stats["partial overlaps"] and stats["suppressed links"] and stats["empty rectangles"]
    assert stats["both spare colours"] and stats["neither spare colour"]
    assert stats["corners"] == stats["prefixes"] + stats["long words"]
    assert stats["lost optimum"]
    assert stats["permuted"] and stats["positive ties"] and stats["cancellations"]
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
