"""Check a postfix prefix evaluator against named permutations.

For each term an empty-prefix pass finds the reachable four-layer reports.
All subsequent tables use that same grid, padded by an unused row. Counts
include failed reports up to the final projection. No arithmetic packet
or prefix-dependent choice of grid is used.
"""

from collections import Counter
from functools import cache
from itertools import product
from math import comb

from jump_annotation_cuts_replay import subsets
from jump_annotation_program_replay import pack, unpack
from jump_annotation_sparse_replay import (
    BITS, accept, capacity, closed, initial, merge, splice, tag, update,
)
from jump_annotation_words_replay import feasible, named
from jump_binary_index_replay import encode, value, scan as compare, walk
from jump_annotation_routes_replay import routes, scan, tape as named_tape
from jump_dag_tape_replay import read
from jump_automatic_replay import closure, realize
from jump_required_subsets_signed_replay import cover_reduction
from jump_slot_machine_replay import check as decode_slots


def postfix(t):
    match t:
        case ('empty',):
            yield t
        case ('leaf', _, i):
            yield 'leaf', i
        case ('fork', l, r):
            yield from postfix(l)
            yield from postfix(r)
            yield 'fork',
        case (op, i, j, child):
            assert op in ('paint', 'link')
            yield from postfix(child)
            yield op, i, j


@cache
def unary(data, op, i, j):
    state = unpack(data)
    used = state[0][0]
    rename = {c: (j, *c[1:]) if op == 'paint' and c[0] == i else c for c in used}
    arcs = frozenset((x, y) for x, y in product(used, repeat=2)
                     if op == 'link' and (x[0], y[0]) == (i, j))
    result = update(state, rename, insert_d=arcs)
    return pack(result), capacity(result)


@cache
def joins(a, b):
    """Unsupported cells can change the validity bit but insert no arcs."""
    union = merge(tag(unpack(a), False), tag(unpack(b), True))
    used = union[0][0]
    live = {(s, x, y) for s, (x, _, out) in used for t, (y, inc, _) in used
            if s != t and out and inc}
    after = {}
    for request in subsets(live):
        result, supported = splice(union, request)
        assert supported
        after[request] = pack(result), capacity(result)
    return live, after


@cache
def passes(data):
    state = unpack(data)
    return closed(state) and accept(state)


@cache
def panels(cells, bits):
    return tuple(chosen for chosen in subsets(set(cells))
                 if all((c in chosen) == b for c, b in zip(cells, bits)))


def entries(grid):
    for report, columns in grid.items():
        for size, weight in enumerate(columns):
            if weight:
                yield report, size, weight


def evaluate(tape, n, palette, prefix, precision, reports=None):
    cells = tuple(product(BITS, palette, palette))
    mask = (1 << precision) - 1
    stack, trace = [], []
    cursor = 0
    for instruction in tape:
        grid = {} if reports is None else {r: [0]*(n+1) for r in reports}

        def add(report, size, count):
            if reports is None:
                grid.setdefault(report, [0]*(n+1))
            if size <= n:
                grid[report][size] = (grid[report][size] + count) & mask

        match instruction:
            case ('empty',):
                add((pack(initial()), True), 0, 1)
            case ('leaf', label):
                pin = prefix[cursor:cursor+2]
                for flags in product(BITS, repeat=2):
                    if flags[:len(pin)] == pin:
                        add((pack(initial((label, *flags))), True), int(flags[1]), 1)
                cursor += 2
            case ('fork',):
                choices = panels(cells, prefix[cursor:cursor+len(cells)])
                cursor += len(cells)
                right, left = stack.pop(), stack.pop()
                for ((a, ok), i, u), ((b, good), j, v) in product(entries(left), entries(right)):
                    live, after = joins(a, b)
                    for choice in choices:
                        active = choice & live
                        data, fits = after[active]
                        add((data, ok and good and fits and active == choice), i+j, (u*v) & mask)
            case (op, i, j):
                for (data, ok), size, count in entries(stack.pop()):
                    result, fits = unary(data, op, i, j)
                    add((result, ok and fits), size, count)
        stack.append(grid)
        trace.append((cursor, grid))
    assert len(stack) == 1
    bins = [0]*(n+1)
    if len(prefix) <= cursor:
        for (data, ok), j, count in entries(stack[0]):
            if ok and passes(data):
                bins[j] = (bins[j]+count) & mask
    return trace, tuple(encode(x, precision) for x in bins)


def variables(tape, palette):
    """Independent variables per subtree. Repeated panel cells share one bit."""
    pending = []
    for node, op in enumerate(tape):
        match op:
            case ('empty',):
                pending.append(())
            case ('leaf', _):
                pending.append(((node, 'in'), (node, 'out')))
            case ('fork',):
                r, l = pending.pop(), pending.pop()
                pending.append(l + r + tuple((node, s, i, j)
                                             for s, i, j in product(BITS, palette, palette)))
        yield pending[-1]


def masses(keys, bits, n):
    pinned = dict(zip(keys, bits))
    if any(pinned[k] != b for k, b in zip(keys, bits)):
        return [0]*(n+1)
    free = set(keys) - pinned.keys()
    fixed = sum(b for k, b in pinned.items() if k[1] == 'out')
    tails = sum(k[1] == 'out' for k in free)
    return [comb(tails, j-fixed) << (len(free)-tails) if j >= fixed else 0
            for j in range(n+1)]


def solve_checks(term, palette, n, arcs, bins, answers, stats):
    code = list(named_tape(term))
    links, order = read(n, code, Counter())
    assert links == set(arcs) and order == closure(n, arcs)
    if any(x == y for x, y in order):
        assert not answers
        stats['cycle rejections'] += 1
        return
    masks, offsets = routes(n, palette, code)
    width = len(masks)
    best = max(j for j, word in enumerate(bins[()]) if value(word))
    assert best == max(j for _, j in answers)
    covers = set(cover_reduction(n, links))
    total = bins[()][best]
    expected = sorted(w for w, j in answers if j == best)
    assert value(total) == len(expected)
    for i in range(len(expected) + 2):
        for padding in (0, width+5):
            index = encode(i, padding)
            if compare(total, index)[1]:
                assert i >= len(expected)
                stats['index rejections'] += 1
                continue
            # Every zero-child prefix on a successful walk is among the probes.
            def count(prefix):
                return value(bins[prefix][best])

            word, rank = walk(width, count, index, False, True, Counter())
            assert (word, rank) == (expected[i], i)
            flags = tuple(word[j] for j in offsets)
            chosen = decode_slots(n, covers, order, flags, Counter())
            seq = realize(n, order, covers, chosen)
            assert sorted(seq) == list(range(n))
            assert all(seq.index(x) < seq.index(y) for x, y in order)
            assert chosen == (set(zip(seq, seq[1:])) & order)
            assert len(chosen) == best
            matrix = tuple(p in chosen for p in product(range(n), repeat=2))
            assert walk(width, count, scan(masks, matrix), True, True, Counter()) == (word, i)
            stats['optimum round trips'] += 1
            stats['nonzero optimum indices'] += i > 0


def check(term, palette, stats):
    tape = tuple(postfix(term))
    labels, arcs, blank = named(term, palette, set())
    n, width = len(labels), len(blank)
    keys = list(variables(tape, palette))
    assert len(keys[-1]) == width
    answers = [(named(term, palette, s)[2], len(s)) for s in feasible(labels, arcs)]
    probes = {(), blank, blank + (False,), (True,)*width}
    for word, _ in answers:
        for i, bit in enumerate(word):
            probes.update((word[:i+1], word[:i] + (not bit,)))
    if width <= 6:
        probes.update(p for k in range(width+1) for p in product(BITS, repeat=k))
    full, _ = evaluate(tape, n, palette, (), width+1)
    reports = {r for _, grid in full for r in grid} | {None}
    stats['terms'] += 1
    stats['cyclic terms'] += not answers
    bins = {}
    for prefix in probes:
        trace, words = evaluate(tape, n, palette, prefix, width+1, reports)
        bins[prefix] = words
        for (cursor, grid), local in zip(trace, keys, strict=True):
            assert len(grid) == len(reports) and not any(grid[None])
            bits = prefix[cursor-len(local):cursor]
            assert list(map(sum, zip(*grid.values()))) == masses(local, bits, n)
            stats['node grids'] += 1
        expected = Counter(size for word, size in answers if word[:len(prefix)] == prefix)
        assert all(len(word) == width+1 for word in words)
        assert list(map(value, words)) == [expected[i] for i in range(n+1)]
        stats['histograms'] += 1
        stats['empty histograms'] += not expected
        stats['overlong'] += len(prefix) > width
        stats['inconsistent'] += not any(masses(keys[-1], prefix, n))
        if not prefix:
            # Force overflow and compare every cell with the full-width run.
            for d in range(min(4, width+1)):
                tiny, truncated = evaluate(tape, n, palette, (), d, reports)
                for (_, exact), (_, low) in zip(trace, tiny, strict=True):
                    for r in reports:
                        assert low[r] == [c % (1 << d) for c in exact[r]]
                assert truncated == tuple(w[:d] for w in words)
                stats['short runs'] += 1
                stats['positive-width root overflows'] += d > 0 and max(expected.values(), default=0) >= 1 << d
    solve_checks(term, palette, n, arcs, bins, answers, stats)


def main():
    stats = Counter()
    empty = ('empty',)
    a, b = ('leaf', 0, 0), ('leaf', 1, 1)
    ab = ('fork', a, b)
    check(empty, (0,), stats)
    check(('fork', empty, empty), (0,), stats)
    check(('fork', a, empty), (0,), stats)
    check(('fork', a, ('leaf', 1, 0)), (0,), stats)
    check(ab, (0, 1), stats)
    check(('link', 0, 1, ab), (0, 1, 0), stats)
    check(('link', 1, 0, ab), (1, 0), stats)
    check(('link', 1, 0, ('link', 0, 1, ab)), (0, 1), stats)
    twins = ('paint', 1, 0, ab)
    check(('link', 0, 1, ('fork', twins, ('leaf', 2, 1))), (0, 1), stats)
    assert stats['positive-width root overflows'] and stats['inconsistent']
    assert stats['nonzero optimum indices'] and stats['cycle rejections']
    print('postfix dense tables', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    main()
