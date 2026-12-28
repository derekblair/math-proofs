"""Compile sparse reports once, then query only masked arithmetic instructions.

Absolute names zero and one denote minus one and one. Instructions use
relative addresses, with the most recent value at address zero. No row is
deleted when its guard fails. Even a failed report has an address.
"""

import gc
from collections import Counter, defaultdict
from functools import cache
from itertools import product

from jump_annotation_cuts_replay import subsets
from jump_annotation_sparse_replay import (
    BITS, accept, capacity, closed, initial, merge, splice, tag, update,
)
from jump_annotation_words_replay import feasible, named
from jump_binary_index_replay import encode, walk


@cache
def colour(c):
    if len(c) == 3:
        label, inc, out = c
        return 4*label + 2*inc + out
    return 2*colour(c[0]) + c[1]


@cache
def restore(code, depth):
    if not depth:
        return code >> 2, bool(code & 2), bool(code & 1)
    return restore(code >> 1, depth-1), bool(code & 1)


def pack(state):
    """Lossless keys for these small reports. Canonicalize every set by sorting."""
    (used, *edges), children = state
    data = bytearray([len(used), *sorted(map(colour, used))])
    for pairs in edges:
        data.append(len(pairs))
        for a, b in sorted((colour(x), colour(y)) for x, y in pairs):
            data.extend((a, b))
    data.append(len(children))
    return bytes(data) + b''.join(sorted(map(pack, children)))


def unpack(data):
    it = iter(data)

    def read(depth):
        used = frozenset(restore(next(it), depth) for _ in range(next(it)))
        edges = tuple(frozenset((restore(next(it), depth), restore(next(it), depth))
                                for _ in range(next(it))) for _ in range(3))
        return (used, *edges), frozenset(read(depth+1) for _ in range(next(it)))

    state = read(0)
    assert next(it, None) is None
    return state


def prepare(term, palette):
    program = []
    width = 0

    def emit(terms):
        """Translate both names at each write, including the sign reversal."""
        def write(line):
            latest = len(program) + 1
            row = tuple((mask, latest - a, latest - b) for mask, a, b in line)
            assert all(0 <= i <= latest and 0 <= j <= latest for _, i, j in row)
            program.append(row)

        ids = {}
        for key, line in terms.items():
            ids[key] = len(program) + 2
            write(line)
            write([((), 0, ids[key])])
        return ids

    def literal(length, choices):
        nonlocal width
        terms = defaultdict(list)
        for bits, key in choices:
            assert len(bits) == length
            mask = ((True, True),) * width + tuple((not b, b) for b in bits)
            terms[key].append((mask, 1, 1))
        width += length
        return emit(terms)

    def panel():
        cells = tuple(product(palette, repeat=2))
        return literal(len(cells), ((tuple(c in chosen for c in cells), frozenset(chosen))
                                    for chosen in subsets(set(cells))))

    def pairs(left, right):
        return emit({(x, y): [((), left[x], right[y])] for x in left for y in right})

    def transfer(rows, transform):
        """Retain a summand per input, even when several map to the same key."""
        terms = defaultdict(list)
        while rows:
            key, name = rows.popitem()
            terms[transform(key)].append(((), name, 1))
        return emit(terms)

    def fork(left, right):
        children = pairs(left, right)
        panels = pairs(panel(), panel())
        # Only active cells can change the four-layer state. Unsupported
        # requests still contribute their own products with a failed bit.
        previous, union, live = None, None, None
        results = {}

        def join(row):
            nonlocal previous, union, live
            children, matrices = row
            (a, live_a, i), (b, live_b, j) = children
            if children != previous:
                previous = children
                results.clear()
                union = merge(tag(unpack(a), False), tag(unpack(b), True))
                used = union[0][0]
                live = {(s, x, y) for s, (x, _, out) in used for t, (y, inc, _) in used
                        if s != t and out and inc}
            requested = frozenset((s, x, y) for s, matrix in zip(BITS, matrices)
                                  for x, y in matrix)
            active = requested & live
            if active not in results:
                state, supported = splice(union, active)
                assert supported
                results[active] = pack(state), live_a and live_b and capacity(state)
            state, ok = results[active]
            return state, ok and active == requested, i+j

        return transfer(pairs(children, panels), join)

    def compile_node(t):
        match t:
            case ('empty',):
                return literal(0, [((), (pack(initial()), True, 0))])
            case ('leaf', _, label):
                return literal(2, ((bits, (pack(initial((label, *bits))), True, int(bits[1])))
                                   for bits in product(BITS, repeat=2)))
            case ('fork', left, right):
                return fork(compile_node(left), compile_node(right))
            case (op, i, j, child):
                assert op in ('paint', 'link')

                def advance(row):
                    data, valid, size = row
                    state = unpack(data)
                    used = state[0][0]
                    rename = {c: (j, *c[1:]) if op == 'paint' and c[0] == i else c for c in used}
                    arcs = frozenset((x, y) for x, y in product(used, repeat=2)
                                     if op == 'link' and x[0] == i and y[0] == j)
                    result = update(state, rename, insert_d=arcs)
                    return pack(result), valid and capacity(result), size

                return transfer(compile_node(child), advance)

    def passed(data):
        state = unpack(data)
        return closed(state) and accept(state)

    root = compile_node(term)
    flags = [(name, valid and passed(data), size)
             for (data, valid, size), name in root.items()]
    return width, program, flags


def evaluate(packet, prefix):
    width, program, flags = packet
    modulus = 1 << (width+1)
    memory = [modulus-1, 1]
    for row in program:
        total = 0
        for mask, i, j in row:
            if not mask or all(pair[bit] for pair, bit in zip(mask, prefix)):
                total += memory[-1-i] * memory[-1-j]
        memory.append(total % modulus)
        if len(memory) % 2 == 0:
            assert (memory[-1] + memory[-2]) % modulus == 0
    result = Counter()
    merged = 0
    for name, passed, size in flags:
        i = len(program) + 1 - name
        assert 0 <= i < len(memory)
        count = memory[-1-i]
        ok = passed and len(prefix) <= width
        key = size if ok else None
        result[key] = (result[key] + count) % modulus
        merged += ok and count > 1
    return result, merged


def check(t, palette, stats, walks):
    packet = prepare(t, palette)
    width, program, flags = packet
    labels, arcs, blank = named(t, palette, set())
    assert width == len(blank)
    stats['terms'] += 1
    stats['instructions'] += len(program)
    stats['root rows'] += len(flags)
    answers = defaultdict(list)
    probes = {(), blank + (False,)}
    for selection in feasible(labels, arcs):
        word = named(t, palette, selection)[2]
        answers[len(selection)].append(word)
        for i, bit in enumerate(word):
            probes.add(word[:i+1])
            probes.add(word[:i] + (not bit,))
    if width <= 6:
        probes.update(p for n in range(width+1) for p in product(BITS, repeat=n))

    # Each independent flag or panel cell contributes one binary choice,
    # even if the palette lists that same cell in several bit positions.
    def variables(node, path=()):
        match node:
            case ('empty',):
                return ()
            case ('leaf', x, _):
                return (x, False), (x, True)
            case ('fork', l, r):
                return variables(l, path+(0,)) + variables(r, path+(1,)) + tuple(
                    (path, s, i, j) for s, i, j in product(BITS, palette, palette))
            case (_, _, _, child):
                return variables(child, path)

    keys = variables(t)
    assert len(keys) == width
    histograms = {}

    def histogram(p):
        if p not in histograms:
            actual, merged = evaluate(packet, p)
            fixed = dict(zip(keys, p))
            consistent = all(fixed[k] == b for k, b in zip(keys, p))
            mass = 2**(len(set(keys))-len(fixed)) if consistent else 0
            assert sum(actual.values()) == mass
            failures = actual.pop(None, 0)
            expected = Counter(j for j, words in answers.items() for w in words if w[:len(p)] == p)
            assert actual == expected
            stats['histograms'] += 1
            stats['empty-prefix failures'] += failures if not p else 0
            stats['overlong'] += len(p) > width
            stats['inconsistent'] += not consistent
            stats['merged passing rows'] += merged
            histograms[p] = actual
        return histograms[p]

    for p in probes:
        histogram(p)
    for j, words in answers.items():
        def count(p):
            return histogram(p)[j]

        assert len(words) == len(set(words))
        for rank, word in enumerate(sorted(words)):
            assert walk(width, count, word, True, True, walks) == (word, rank)
            assert walk(width, count, encode(rank), False, True, walks) == (word, rank)
            stats['round trips'] += 1
            stats['nonzero ranks'] += rank != 0


def main():
    stats, walks = Counter(), Counter()
    empty = ('empty',)
    a, b = ('leaf', 'a', 0), ('leaf', 'b', 1)
    ab = ('fork', a, b)
    check(empty, (0,), stats, walks)
    check(a, (0,), stats, walks)
    check(('fork', empty, a), (0,), stats, walks)
    check(('fork', a, ('leaf', 'b', 0)), (0,), stats, walks)
    check(('link', 0, 1, ab), (0, 1, 0), stats, walks)
    check(('link', 1, 0, ab), (1, 0), stats, walks)
    check(('link', 1, 0, ('link', 0, 1, ab)), (0, 1), stats, walks)
    twins = ('paint', 1, 0, ab)
    check(('link', 0, 1, ('fork', twins, ('leaf', 'c', 1))), (0, 1), stats, walks)
    assert stats['nonzero ranks'] and stats['merged passing rows'] and stats['inconsistent']
    print('shared programs', dict(sorted(stats.items())))
    print('binary walks', dict(sorted(walks.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    # The short-lived, nested immutable reports have no cycles.
    gc.disable()
    main()
