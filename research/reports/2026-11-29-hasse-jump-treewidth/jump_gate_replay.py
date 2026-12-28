"""Compare reusable arithmetic gates to the numerical annotation reader.

Small synthetic directories exercise malformed tapes and repeated addresses.
A four-state directory recognizes the selections of the specific stars below.
Neither experiment constructs the full four-level report domain.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import permutations, product
from random import Random

from jump_annotation_routes_replay import feasible, named, routes, scan, tape
from jump_binary_index_replay import encode, walk

BITS = (False, True)


@dataclass
class Book:
    rows: tuple
    panels: tuple
    blank: int
    accepting: set
    bits: set
    flags: dict
    unary: dict
    fork: dict


def direct(book, k, colours, n, code, prefix, precision):
    """Interpret the original tape. Every occurrence gets its own row."""
    stack, trace = [], []
    cells = tuple(product(colours, repeat=2))
    cursor, mod = 0, 1 << precision

    def choices(start):
        pairs = tuple(zip(cells, prefix[start:]))
        return [p for p in book.panels if all(
            ((p, i, j) in book.bits) == bit for (i, j), bit in pairs)]

    for op, x, y in code:
        i, j = (c if c < k else 0 for c in (x, y))
        totals = Counter()
        if op == 0:
            totals[book.blank, 0] = 1
        elif op == 1:
            for a, b in product(BITS, repeat=2):
                if all(u == v for u, v in zip((a, b), prefix[cursor:])):
                    totals[book.flags.get((i, a, b), 0), int(b)] += 1
            cursor += 2
        elif op == 2:
            right = stack.pop() if stack else ()
            left = stack.pop() if stack else ()
            for ((s, a), u), ((t, b), v), p, q in product(
                    left, right, choices(cursor), choices(cursor + len(cells))):
                totals[book.fork.get((s, t, p, q), 0), a+b] += u*v
            cursor += 2*len(cells)
        else:
            for (s, a), u in (stack.pop() if stack else ()):
                totals[book.unary.get((op == 3, i, j, s), 0), a] += u
        frame = tuple((key, totals[key] % mod) for key in product(book.rows, range(n+1)))
        stack.append(frame)
        trace.append((cursor, frame))
    root = stack[-1] if stack and len(prefix) <= cursor else ()
    bins = tuple(sum(v for (s, a), v in root if s in book.accepting and a == j) % mod
                 for j in range(n+2))
    return trace, bins


def prepare(book, k, colours, n, code):
    grid = tuple(product(book.rows, range(n+1)))
    words = [(p, tuple((p, i, j) in book.bits for i, j in product(colours, repeat=2)))
             for p in book.panels]
    program = []
    for op, i, j in code:
        if i >= k:
            i = 0
        if j >= k:
            j = 0
        if op == 0:
            gates = [((book.blank, 0), (0, 0), (0, 0), (), ())]
        elif op == 1:
            gates = [((book.flags.get((i, a, b), 0), int(b)), (0, 0), (0, 0), (a, b), ())
                     for a, b in product(BITS, repeat=2)]
        elif op == 2:
            gates = [((book.fork.get((s, t, p, q), 0), a+b), (s, a), (t, b), u, v)
                     for (s, a), (t, b), (p, u), (q, v) in product(grid, grid, words, words)]
        else:
            gates = [((book.unary.get((op == 3, i, j, s), 0), a), (s, a), (s, a), (), ())
                     for s, a in grid]
        program.append((op, gates))
    return grid, frozenset(book.accepting), len(colours)**2, program


def evaluate(packet, prefix, precision, columns):
    """Use the same grid and gate lists for all prefixes and column lists."""
    grid, passing, area, program = packet
    stack, trace = [], []
    cursor, mask = 0, (1 << precision) - 1
    for tag, gates in program:
        delta = 2 if tag == 1 else 2*area if tag == 2 else 0
        arity = 0 if tag < 2 else 2 if tag == 2 else 1
        # If two grid entries have the same key, their values agree.
        # The gate list itself still carries both occurrences.
        args = [dict(reversed(stack.pop())) for _ in range(min(len(stack), arity))]
        values = Counter()
        if len(args) == arity:
            probe = prefix[cursor:cursor+delta]
            for dest, left, right, front, back in gates:
                if (front + back)[:len(probe)] != probe:
                    continue
                factor = 1 if arity == 0 else args[0][left] if arity == 1 else (
                    args[1][left] * args[0][right] & mask)
                values[dest] = (values[dest] + factor) & mask
        cursor += delta
        stack.append(tuple((key, values[key]) for key in grid))
        trace.append((cursor, stack[-1]))
    totals = Counter()
    if stack and cursor >= len(prefix):
        for (s, a), coefficient in stack[-1]:
            if s in passing:
                totals[a] += coefficient
    return trace, tuple(totals[j] & mask for j in columns)


def compare(book, k, colours, n, code, probes, stats, truncate=False):
    packet = prepare(book, k, colours, n, code)
    width = sum(2 if op == 1 else 2*len(colours)**2 if op == 2 else 0 for op, _, _ in code)
    stats['packets'] += 1
    stats['gates'] += sum(len(g) for _, g in packet[3])
    columns = (n+1, *reversed(range(n+1)), n)
    for prefix in sorted(probes):
        for d in ([0, 1, 2, width+1] if truncate and not prefix else [width+1]):
            expected, bins = direct(book, k, colours, n, code, prefix, d)
            actual, reply = evaluate(packet, prefix, d, columns)
            assert actual == expected
            assert reply == tuple(bins[j] for j in columns)
            assert len(prefix) <= width or not any(reply)
            stats['comparisons'] += 1
            stats['frames'] += len(actual)
            stats['overlong'] += len(prefix) > width
            stats['low precision'] += d < width+1
    return packet


def synthetic(stats):
    rng = Random(19671)
    a, b, fork = (1, 0, 0), (1, 1, 1), (2, 0, 0)
    paint, link, other = (3, 0, 1), (4, 1, 0), (17, 9, 2)
    tapes = [(), (fork,), (a, fork), (other, b), (paint, fork, a, fork),
             (a, b), ((0, 4, 2), a, fork, link), (a, b, fork, paint, other)]
    for k in (0, 1, 2):
        for rows, panels in [((), (0,)), ((0, 1), ()), ((1, 0, 1), (0, 1, 0))]:
            colours = (1, 0, 1) if k else ()
            book = Book(rows, panels, 1, {0, 1}, {(1, 1, 0), (0, 0, 0)},
                        {key: rng.randrange(2) for key in product(BITS, repeat=3)},
                        {key: rng.randrange(2) for key in product(BITS, repeat=4)},
                        {key: rng.randrange(2) for key in product(BITS, repeat=4)})
            for code in tapes:
                width = sum(2 if op == 1 else 2*len(colours)**2 if op == 2 else 0
                            for op, _, _ in code)
                probes = {tuple(rng.choice(BITS) for _ in range(i)) for i in range(width+2)}
                probes.add((True,)*width)
                packet = compare(book, k, colours, 2, code, probes, stats, truncate=True)
                if k == 0 and len(rows) == 3 and code == tapes[-1]:
                    _, bins = evaluate(packet, (), width+1, range(3))
                    assert bins != direct(book, k, colours, 2, code, (), 1)[1][:3]
                    stats['wrap controls'] += 1


def stars(stats):
    # Reject 0, closed 1, pending outgoing 2, pending incoming 3.
    # A fork consumes a matching pair only at the specified panel bit.
    flags = {(0, 0, 0): 1, (0, 0, 1): 2, (1, 0, 0): 1, (1, 1, 0): 3}
    fork = {(1, 1, 0, 0): 1, (2, 1, 0, 0): 2, (1, 2, 0, 0): 2,
            (2, 3, 1, 0): 1, (3, 2, 0, 1): 1}
    book = Book((2, 0, 3, 1), (1, 0), 1, {1}, {(1, 0, 1)}, flags,
                {(False, 0, 1, 1): 1}, fork)
    for a, b, c in permutations(range(3)):
        pair = ('fork', ('leaf', a, 0), ('leaf', b, 0))
        sink = ('leaf', c, 1)
        for children, colours in [((pair, sink), (0, 1)), ((sink, pair), (1, 0, 1))]:
            term = ('link', 0, 1, ('fork', *children))
            labels, arcs, blank = named(term, colours, set())
            code = tuple(tape(term))
            masks, offsets = routes(3, colours, code)
            width = len(masks)
            assert width == len(blank)
            family = {named(term, colours, s)[2]: s for s in feasible(labels, arcs)}
            assert len(family) == 3
            probes = {(), blank + (True,)}
            for w in family:
                for i in range(width):
                    probes.update((w[:i+1], w[:i]+(not w[i],)))
            packet = compare(book, 2, colours, 3, code, probes, stats)
            answers = {}
            for p in probes:
                _, bins = evaluate(packet, p, width+1, range(4))
                truth = Counter(len(s) for w, s in family.items() if w[:len(p)] == p)
                assert bins == tuple(truth[j] for j in range(4))
                answers[p] = bins
                stats['permutation comparisons'] += 1
            for word, selected in family.items():
                j = len(selected)
                count = lambda p: answers[p][j]
                index = sorted(w for w, s in family.items() if len(s) == j).index(word)
                bits = tuple(e in selected for e in product(range(3), repeat=2))
                assert walk(width, count, scan(masks, bits), True, True, Counter()) == (word, index)
                got, i = walk(width, count, encode(index, width+1), False, True, Counter())
                assert (got, i) == (word, index)
                slots = tuple(got[h] for h in offsets)
                recovered = {(u, v) for u, v in arcs if slots[2*u+1] and slots[2*v]}
                assert recovered == selected
                stats['matrix round trips'] += 1
                stats['nonzero ranks'] += index > 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    stats = Counter()
    synthetic(stats)
    stars(stats)
    assert stats['nonzero ranks'] and stats['wrap controls']
    print('annotation gates', dict(sorted(stats.items())))
