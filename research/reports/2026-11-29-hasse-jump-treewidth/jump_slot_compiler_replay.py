"""Emit signed packets from anonymous postorder tapes, then audit every row."""

from array import array
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from types import SimpleNamespace

from jump_extrema_program_replay import cells, compress, connect, examples, run
from jump_extrema_tables_replay import coalesce
from jump_orientation_replay import evaluate
from jump_required_subsets_signed_replay import direct, weak_orders
from jump_slot_packed_replay import packed
from jump_slot_syntax_replay import decorate, postorder, read_links, suppress


def mark(tape):
    pending = [False]
    annotated = []
    n = 0
    for op in reversed(tape):
        bank = pending.pop() if pending else False
        tag = op[0]
        if tag == 2:
            pending.extend((False, True))
        elif tag >= 3:
            pending.append(bank)
        n += tag == 1
        annotated.append((bank, *op))
    return n, reversed(annotated)


def pins(support):
    return tuple(product(support, (0, 1)))


@cache
def shapes(support):
    tokens = pins(support)
    rows = [tuple(zip(tokens, ranks, bits, strict=True))
            for ranks in weak_orders(len(tokens))
            for bits in product((False, True), repeat=len(tokens))]
    rows.sort(key=lambda s: tuple(2*rank+flag for _, rank, flag in s))
    return tuple(rows)


@cache
def layout(support, bank, flip):
    """The same bank and support always regenerate the same row order."""
    rows = shapes(support)
    return tuple(reversed(rows)) if bank and flip else rows


def locate(frame, n, bank, flip):
    base, support = frame
    keys = layout(support, bank, flip)
    width = n + 1
    return {view: base + 2*(len(keys)*width-i) for i, view in enumerate(keys)}


def join(n, left, right, flip, lines, stats):
    """Restrict a dense joint order to find its unique pair of child addresses."""
    a, b = pins(left[1]), pins(right[1])
    m = len(a) + len(b)
    u = locate(left, n, False, flip)
    v = locate(right, n, True, flip)
    for ranks in weak_orders(m):
        x, y = compress(ranks[:len(a)]), compress(ranks[len(a):])
        sign = (len(set(x)) + len(set(y)) + len(set(ranks))) % 2
        for bits in product((False, True), repeat=m):
            first = u[tuple(zip(a, x, bits[:len(a)], strict=True))] + sign
            second = v[tuple(zip(b, y, bits[len(a):], strict=True))]
            target = coalesce(zip(a+b, ranks, bits, strict=True))
            for i in range(n+1):
                for j in range(n+1-i):
                    lines[target, i+j].extend((first-2*len(u)*i, second-2*len(v)*j))
    expected = len(weak_orders(m)) * 2**m * (n+1)*(n+2)//2
    assert sum(map(len, lines.values())) == 2*expected
    stats["joint products"] += expected
    stats["same support forks"] += left[1] == right[1]


def piece(k, n, base, node, l, r, flip, stats):
    """Only the current opcode, offsets, sizes and occupied colours enter here."""
    bank, op, i, j = node
    rename = lambda c: j if c == i else c
    support = (set() if op == 0 else {i} if op == 1 else
               set(l[1]) | set(r[1]) if op == 2 else
               set(map(rename, l[1])) if op == 3 else set(l[1]))
    if not support.issubset(range(k)):
        stats["guard failures"] += 1
        return (), [], []
    support = tuple(sorted(support))
    lines = defaultdict(cells)
    if op < 2:
        view = tuple((p, 0, True) for p in pins(support))
        lines[view, 0].extend((1-op, 1))
    elif op == 2:
        join(n, l, r, flip, lines, stats)
    else:
        names = locate(l, n, bank, flip)
        for s, pos in names.items():
            if op == 3:
                z = coalesce(((rename(c), d), x, h) for (c, d), x, h in s), 0
            else:
                z = connect(s, i, j)
            if z is None:
                continue
            target, increase = z
            for d in range(n+1-increase):
                lines[target, d+increase].extend((pos-2*len(names)*d+increase, 1))
                stats["tie products"] += increase

    block = []
    tags = []
    rows = layout(support, bank, flip)
    for d in range(n, -1, -1):
        for s in reversed(rows):
            newest = base + len(block) + 1
            terms = lines.pop((s, d), ())
            if op == 2 and terms:
                it = iter(terms)
                terms = [x for pair in sorted(zip(it, it, strict=True)) for x in pair]
            # Malformed tapes may ask for a missing child's name. Lean's
            # natural subtraction saturates. Valid inputs never need this.
            stats["saturated references"] += sum(u > newest for u in terms)
            block.append(array("I", (max(0, newest-u) for u in terms)))
            block.append((newest+1, 0))
            tags.append((newest+1, d))
            stats["empty sums"] += not terms
    assert not lines
    tags = [(base+len(block)+1-u, d) for u, d in reversed(tags)]
    assert [p for p, _ in tags] == list(range(1, len(block), 2))
    return support, block, tags


def compile_tape(k, tape, flip, stats):
    n, nodes = mark(tape)
    plan, stack, trace = [], [], []
    cap = (2*k+1)**(2*k) * 2**(2*k) * (n+1)
    for ix, node in enumerate(nodes, 1):
        bank, op, i, j = node
        right = stack[-1] if stack else (0, ())
        left = (stack[-2] if len(stack) > 1 else (0, ())) if op == 2 else right
        offset = len(plan)
        support, block, tags = piece(k, n, offset, node, left, right, flip, stats)
        if op >= 2:
            del stack[-(2 if op == 2 else 1):]
        stack.append((offset, support))
        plan.extend(block)
        assert len(stack) <= ix and len(plan) <= 2*ix*cap
        assert len(tags) <= cap and len(block) == 2*len(tags)
        assert all(a <= len(plan)+1 and d <= n for a, d in tags)
        assert all(len(line)//2 <= cap*cap*(4*k+1)**(4*k)+cap+2 for line in block)
        assert all(start <= len(plan) and len(colors) <= k for start, colors in stack)
        trace.append((node, offset, support, tags))
        stats["prefixes"] += 1
    return n, plan if n else [], trace


def audit(tape, k, flip, stats):
    n, plan, trace = compile_tape(k, tape, flip, stats)
    colors, arcs = read_links(tape, k, stats, True)
    assert n == len(colors)
    expected = direct(n, arcs)
    model = SimpleNamespace(n=n, plan=plan, stats=stats, tables=[])
    root = {(): [(1, 0)]}
    # Only the independent audit stack contains vertex names and graph syntax.
    stack, next_id = [], 0
    for (bank, op, i, j), base, used, tags in trace:
        if op == 0:
            term = "empty", i
        elif op == 1:
            term = "leaf", next_id, i
            next_id += 1
        elif op == 2:
            r, rb = stack.pop()
            l, lb = stack.pop()
            assert not lb and rb
            term = "fork", l, r
        else:
            child, cb = stack.pop()
            assert cb == bank
            term = ("paint" if op == 3 else "link"), i, j, child
        stack.append((term, bank))
        labels, edges, _ = evaluate(term, range(k), True)
        assert set(used) == set(labels.values())
        if n:
            positions = locate((base, used), n, bank, flip)
            stride = 2*len(positions)
            root = {s: [(pos-stride*d, pos-stride*d+1) for d in range(n+1)]
                    for s, pos in positions.items()}
            end = base + 2*len(tags)
            assert tags == [(end+1-row[d][0], d)
                            for d in range(n+1) for row in root.values()]
            model.tables.append((root, tuple(sorted(labels.items())), tuple(sorted(edges))))
    assert len(stack) == 1 and not stack[0][1]
    assert (labels, edges) == (colors, arcs)
    return run(model, root, expected)


def main():
    stats = Counter()
    extraction = Counter()

    @cache
    def check(tape, k):
        cleaned = suppress(tape, k)
        stats["suppressed"] += len(tape)-len(cleaned)
        assert read_links(tape, k, stats, False) == read_links(cleaned, k, stats, True)
        a = audit(cleaned, k, False, stats)
        b = audit(cleaned, k, True, stats)
        assert a == b
        stats["tapes"] += 1
        return a

    for term in examples():
        tape = tuple(decorate(postorder(term), 3, (), 0, 0))
        check(tape, 3)

    # The second direction can bring both temporary colours into use.
    # The samples come solely from the emitted signed packets.
    for n, term in [(1, ("leaf", 0, 0)), (2, ("fork", ("leaf", 1, 0), ("leaf", 0, 0)))]:
        for word in [(), (0,), (1,), (0, 1), (1, 0)]:
            def sample(a, b):
                tape = tuple(decorate(postorder(term), 1, word, a, b))
                return check(tape, 3)

            answer = packed(n, word.count(0), word.count(1), sample, extraction)
            assert answer == ({} if any(word) else {0: 1})
    # At the sink of a star, one private source is interchangeable with
    # each original source. Use a two-colour presentation for these cells.
    # Forbidding the incoming slot leaves only the empty required subset.
    # Requiring it leaves one singleton for each original source.
    def star(m):
        incoming = ("leaf", 1, 0)
        for x in range(2, m+1):
            incoming = "fork", incoming, ("leaf", x, 0)
        t = "link", 0, 1, ("fork", incoming, ("leaf", 0, 1))
        return check(tuple(decorate(postorder(t), 2, (), 0, 0)), 2)

    for m in (1, 2):
        def cell(a, b):
            return star(m+a+b)

        assert packed(m+1, 1, 0, cell, extraction) == {0: 1}
        assert packed(m+1, 0, 1, cell, extraction) == {1: m}
    assert not stats["saturated references"]
    # Malformed inputs exercise defaults, the guard and prefix bounds only.
    for tape in [(), ((2, 0, 0),), ((1, 9, 0), (3, 9, 0)), ((4, 1, 0), (0, 0, 0)),
                 ((1, 0, 0), (2, 0, 0), (3, 0, 3), (9, 0, 1))]:
        compile_tape(2, tape, False, stats)
        stats["malformed"] += 1
    assert stats["saturated references"] > 0
    assert stats["guard failures"] == 2 and stats["suppressed"] > 0
    assert stats["signed pairs"]*2 == stats["lines"]
    print("Emission", dict(sorted(stats.items())))
    print("Extraction", dict(sorted(extraction.items())))


if __name__ == "__main__":
    main()
