"""Compare postorder address lists and leaf positions with semantic probes.

For the index walks the prefix counts come from enumerating extensions and
subsets of their bumps. This isolates the matrix interface from the packet.
"""

from collections import Counter
from itertools import permutations, product

from jump_annotation_words_replay import feasible, named, outgoing
from jump_automatic_replay import closure, realize
from jump_binary_index_replay import encode, walk
from jump_required_subsets_signed_replay import cover_reduction
from jump_slot_machine_replay import check as decode_slots, flags
from jump_weighted_index_replay import addresses


def tape(term):
    match term:
        case ('empty',):
            yield 0, 0, 0
        case ('leaf', v, i):
            yield 1, i, v
        case ('fork', left, right):
            yield from tape(left)
            yield from tape(right)
            yield 2, 0, 0
        case (op, i, j, child):
            yield from tape(child)
            yield {'paint': 3, 'link': 4}[op], i, j
        case _:
            raise ValueError(term)


def routes(n, palette, code):
    pairs = list(product(range(n), repeat=2))
    stack, rows = [], []
    for op, i, j in code:
        if op == 0:
            stack.append([])
        elif op == 1:
            rows.append((j + 1, [x*n + y for x, y in pairs if x != j and y == j]))
            rows.append((0, [x*n + y for x, y in pairs if x == j and y != j]))
            stack.append([(j, i)])
        elif op == 2:
            right, left = stack.pop(), stack.pop()
            for src, dst in ((left, right), (right, left)):
                for a, b in product(palette, repeat=2):
                    rows.append((0, [x*n + y for x, y in pairs
                                     if (x, a) in src and (y, b) in dst]))
            stack.append(left + right)
        elif op == 3:
            stack[-1] = [(x, j if k == i else k) for x, k in stack[-1]]
        else:
            assert op == 4
    assert len(stack) == 1
    tags = [tag for tag, _ in rows]
    offsets = [tags.index(v + 1) + d for v in range(n) for d in (0, 1)]
    return [mask for _, mask in rows], offsets


def scan(masks, bits):
    return tuple(any(i < len(bits) and bits[i] for i in row) for row in masks)


def matrices(n):
    for length in range(n*n + 2):
        if n <= 3:
            yield from product((False, True), repeat=length)
        else:
            yield (True,) * length
            yield tuple(i % 3 == 0 for i in range(length))


def check(term, palette, stats, walks, recovery):
    labels, arcs, blank = named(term, palette, set())
    n = len(labels)
    assert set(labels) == set(range(n))
    masks, offsets = routes(n, palette, tape(term))
    ends, width = outgoing(term, len(palette))
    positions = {x: (i - 1, i) for x, i in zip(labels, ends)}
    assert offsets == [i for x in range(n) for i in positions[x]]
    assert len(blank) == width == len(masks)
    pairs = list(product(range(n), repeat=2))
    assert masks == addresses(term, palette, pairs, positions, width)
    stats['terms'] += 1
    stats['permuted leaves'] += list(labels) != list(range(n))
    stats['singleton probes'] += len(pairs)
    stats['masks'] += width
    stats['offsets'] += len(offsets)
    stats['addresses'] += sum(map(len, masks))
    stats['multiple addresses'] += sum(len(row) > 1 for row in masks)
    for bits in matrices(n):
        # A loop has no endpoint outside its own leaf. The two children
        # of any fork are disjoint, so no diagonal can enter a panel.
        selected = {(x, y) for (x, y), bit in zip(pairs, bits) if bit and x != y}
        word = scan(masks, bits)
        assert word == named(term, palette, selected)[2]
        assert tuple(word[i] for i in offsets) == flags(n, selected)
        stats['matrix scans'] += 1
        stats['short'] += len(bits) < n*n
        stats['long'] += len(bits) > n*n
        stats['active diagonal'] += any(x == y and bit for (x, y), bit in zip(pairs, bits))

    covers, order = cover_reduction(n, arcs), closure(n, arcs)
    family = {s: named(term, palette, s)[2] for s in feasible(labels, arcs)}
    assert len(set(family.values())) == len(family)

    def test_group(group, kind):
        expected = sorted(family[s] for s in group)

        def count(prefix):
            return sum(w[:len(prefix)] == prefix for w in expected)

        for s in group:
            matrix = tuple(e in s for e in pairs)
            word, rank = walk(width, count, scan(masks, matrix), True, True, walks)
            assert family[s] == word == expected[rank]
            result = walk(width, count, encode(rank, width + 1), False, True, walks)
            assert result == (word, rank)
            slots = tuple(result[0][i] for i in offsets)
            chosen = decode_slots(n, set(covers), order, slots, recovery)
            assert chosen == s
            seq = realize(n, order, set(covers), chosen)
            assert sorted(seq) == list(range(n))
            assert all(seq.index(x) < seq.index(y) for x, y in order)
            bumps = set(zip(seq, seq[1:])) & order
            assert chosen <= bumps
            if kind == 'size' and len(s) == max(map(len, family)):
                assert chosen == bumps
            stats[kind + ' round trips'] += 1
            stats[kind + ' nonzero ranks'] += rank > 0

    for size in range(n + 1):
        test_group([s for s in family if len(s) == size], 'size')
    for values in product((-3, 0, 2), repeat=len(covers)):
        weights = dict(zip(covers, values))
        scores = {s: sum(weights[e] for e in s) for s in family}
        best = max(scores.values())
        test_group([s for s in family if scores[s] == best], 'signed')
        stats['signed inputs'] += 1


def examples():
    empty = ('empty',)
    a, b = ('leaf', 0, 0), ('leaf', 1, 1)
    for t in (empty, ('fork', empty, empty), a, ('fork', a, empty),
              ('fork', empty, a), ('fork', a, ('leaf', 1, 0))):
        yield t, (0,)
    for i, j in ((0, 1), (1, 0)):
        yield ('link', i, j, ('fork', b, a)), (1, 0, 1)
    for names in permutations(range(3)):
        x, y, z = [('leaf', v, i) for i, v in enumerate(names)]
        xy = ('fork', x, y)
        twins = ('paint', 1, 0, xy)
        yield ('link', 2, 0, ('fork', twins, z)), (2, 0, 1, 2)
        chain = ('link', 1, 2, ('fork', ('link', 0, 1, xy), z))
        yield ('link', 0, 2, ('link', 0, 2, chain)), (0, 1, 2)
    c, d = ('leaf', 2, 2), ('leaf', 3, 3)
    left = ('link', 0, 2, ('fork', a, c))
    right = ('link', 1, 3, ('fork', b, d))
    yield ('link', 0, 3, ('fork', left, right)), (0, 1, 2, 3)
    # The paint in the second child must leave the left frame intact.
    left = ('paint', 1, 0, ('fork', b, a))
    right = ('paint', 0, 2, ('fork', c, ('leaf', 3, 0)))
    square = ('link', 0, 2, ('fork', left, right))
    yield ('fork', empty, ('fork', square, empty)), (2, 0, 1, 0)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    stats, walks, recovery = Counter(), Counter(), Counter()
    for term, palette in examples():
        check(term, palette, stats, walks, recovery)
    assert stats['size nonzero ranks'] and stats['signed nonzero ranks']
    assert recovery['max changes'] and walks['runs'] == 2 * recovery['words']
    print('annotation routes', dict(sorted(stats.items())))
    print('binary walks', dict(sorted(walks.items())))
    print('slot recovery', dict(sorted(recovery.items())))
