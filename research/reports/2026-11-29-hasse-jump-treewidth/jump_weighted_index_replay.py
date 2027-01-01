"""Signed optimal selections in the postorder bit order of the expression.

Materialize named-port transitions once per term. Only supported panels
and capacity-respecting states are materialized. As in the weighted replay,
skip open final forks and, on three or four vertices, requests outside the given DAG.
The independent side enumerates extensions and all subsets of their bumps.
"""

import gc
from collections import Counter
from itertools import permutations, product

from jump_annotation_cuts_replay import subsets
from jump_annotation_program_replay import pack, unpack
from jump_annotation_sparse_replay import (
    BITS, accept, capacity, closed, initial, merge, splice, tag, update,
)
from jump_annotation_words_replay import named, outgoing
from jump_automatic_replay import closure, realize
from jump_binary_index_replay import encode, walk
from jump_required_subsets_signed_replay import cover_reduction
from jump_slot_machine_replay import check as decode_slots


def prepare(term, palette, allowed):
    """Each row has one alternative per incoming transition, even on ties."""
    cells = tuple(product(BITS, palette, palette))
    program = []
    offset = 0

    def visit(node, terminal):
        nonlocal offset
        rows = {}

        def emit(state, slots, bits=(), children=(), fresh=()):
            if capacity(state):
                key = pack(state), tuple(sorted(slots))
                if key not in rows:
                    rows[key] = len(program)
                    program.append([])
                program[rows[key]].append((offset, bits, children, fresh))

        match node:
            case ('empty',):
                emit(initial(), ())
            case ('leaf', x, i):
                for flags in product(BITS, repeat=2):
                    slots = [(i, d, x) for d, bit in enumerate(flags) if bit]
                    emit(initial((i, *flags)), slots, flags)
                offset += 2
            case ('fork', left, right):
                ls, rs = visit(left, False), visit(right, False)
                for ((a, u), first), ((b, v), second) in product(ls.items(), rs.items()):
                    ids = {(s, i, d): x for s, arm in enumerate((u, v)) for i, d, x in arm}
                    live = {(s, i, j): ((s, i, 1), (t, j, 0))
                            for (s, i, d), x in ids.items() if d
                            for (t, j, e), y in ids.items() if s != t and not e
                            if allowed is None or (x, y) in allowed}
                    union = None
                    for req in subsets(live):
                        consumed = {p for cell in req for p in live[cell]}
                        if terminal and len(consumed) != len(ids):
                            continue
                        if union is None:
                            union = merge(tag(unpack(a), False), tag(unpack(b), True))
                        state, supported = splice(union, req)
                        assert supported and (not terminal or closed(state))
                        remaining = [(i, d, x) for (s, i, d), x in ids.items()
                                     if (s, i, d) not in consumed]
                        fresh = tuple((ids[p], ids[q]) for p, q in map(live.__getitem__, req))
                        emit(state, remaining, tuple(c in req for c in cells),
                             (first, second), fresh)
                offset += len(cells)
            case (op, i, j, child):
                assert op in ('paint', 'link')

                def paint(k):
                    return j if op == 'paint' and k == i else k

                for (data, slots), source in visit(child, terminal).items():
                    state = unpack(data)
                    used = state[0][0]
                    rename = {c: (paint(c[0]), *c[1:]) for c in used}
                    arcs = {(x, y) for x, y in product(used, repeat=2)
                            if op == 'link' and x[0] == i and y[0] == j}
                    emit(update(state, rename, insert_d=arcs),
                         [(paint(k), d, x) for k, d, x in slots], children=(source,))
            case _:
                raise ValueError(node)
        return rows

    root = visit(term, True)
    passed = [i for (data, slots), i in root.items() if not slots and accept(unpack(data))]
    return offset, program, passed


def guard(program, passed, weights, stats):
    """Compute the clipped maximum independently of signs and prefix guards."""
    scores, choices = [], []
    for row in program:
        def score(transition):
            _, _, children, fresh = transition
            return sum(scores[i] for i in children) + sum(max(0, weights[e]) for e in fresh)

        best = max(map(score, row))
        tied = []
        for edge in row:
            start, bits, children, fresh = edge
            if score(edge) < best:
                stats['dominated transitions'] += 1
            elif any(weights[e] < 0 for e in fresh):
                stats['negative transitions at clipped maximum'] += 1
            else:
                tied.append((start, bits, children))
        scores.append(best)
        choices.append(tied)
        stats['rows with tied transitions'] += len(tied) > 1
    optimum = max(scores[i] for i in passed)
    roots = [i for i in passed if scores[i] == optimum]
    stats['suboptimal passing rows'] += len(passed) - len(roots)
    return optimum, choices, roots


def evaluate(width, choices, roots, prefix):
    if len(prefix) > width:
        return 0
    counts = []
    for row in choices:
        total = 0
        for start, bits, children in row:
            fixed = prefix[start:start+len(bits)]
            if fixed == bits[:len(fixed)]:
                ways = 1
                for child in children:
                    ways *= counts[child]
                total += ways
        counts.append(total)
    return sum(counts[i] for i in roots)


def addresses(term, palette, pairs, positions, width):
    """Transpose singleton words to lists of row-major input addresses."""
    masks = [[] for _ in range(width)]
    for address, (x, y) in enumerate(pairs):
        word = named(term, palette, {(x, y)})[2]
        assert len(word) == width
        if x == y:
            # named sees a loop at both leaf flags. Neither endpoint is
            # outside that leaf, so the two slot tests must ignore it.
            assert tuple(i for i, bit in enumerate(word) if bit) == positions[x]
            continue
        for i, bit in enumerate(word):
            if bit:
                masks[i].append(address)
    return masks


def masked_word(masks, matrix):
    return tuple(any(matrix[i] for i in row) for row in masks)


def check(term, palette, stats, walks, recovery, ranking):
    labels, arcs, blank = named(term, palette, set())
    n = len(labels)
    assert set(labels) == set(range(n))
    width, program, passed = prepare(term, palette, arcs if n >= 3 else None)
    # The keys of named's dictionary follow the leaves, even after paints.
    # outgoing skips two entire palette squares after each pair of children.
    outputs, end = outgoing(term, len(palette))
    assert width == len(blank) == end and len(outputs) == n
    positions = {x: (i-1, i) for x, i in zip(labels, outputs)}
    order = closure(n, arcs)
    actual = {seq: arcs.intersection(zip(seq, seq[1:])) for seq in permutations(range(n))
              if all(seq.index(x) < seq.index(y) for x, y in arcs)}
    possible = {s for bumps in actual.values() for s in subsets(bumps)}
    stats['terms'] += 1
    stats['rows'] += len(program)
    stats['transitions'] += sum(map(len, program))
    family = {s: named(term, palette, s)[2] for s in possible}
    assert len(family) == len(set(family.values()))
    pairs = tuple(product(range(n), repeat=2))
    masks = addresses(term, palette, pairs, positions, width)
    ranking['singletons'] += len(pairs)
    ranking['ignored diagonals'] += n
    ranking['masks'] += len(masks)
    ranking['addresses'] += sum(map(len, masks))
    ranking['multiple addresses'] += sum(len(row) > 1 for row in masks)
    probes = {()}
    for selection, word in family.items():
        assert masked_word(masks, tuple(e in selection for e in pairs)) == word
        assert masked_word(masks, tuple(x == y or (x, y) in selection for x, y in pairs)) == word
        ranking['feasible words'] += 1
        for i in range(width+1):
            probes.update(word[:i] + (bit,) for bit in BITS)
    if width <= 6:
        probes.update(p for i in range(width+1) for p in product(BITS, repeat=i))

    covers = cover_reduction(n, arcs)
    for values in product((-7, 0, 2, 2**96+3), repeat=len(covers)):
        weights = dict.fromkeys(product(labels, repeat=2), 2**128)
        weights.update(zip(covers, values))
        scores = {s: sum(weights[e] for e in s) for s in family}
        best = max(scores.values())
        winners = sorted(family[s] for s in family if scores[s] == best)
        optimum, choices, roots = guard(program, passed, weights, stats)
        assert optimum == best
        stats['matrices'] += 1
        stats['ties at zero'] += best == 0 and len(winners) > 1
        stats['positive ties'] += best > 0 and len(winners) > 1
        stats['over 64 bits'] += best.bit_length() > 64
        answers = {}

        def count(p):
            if p not in answers:
                actual = evaluate(width, choices, roots, p)
                assert actual == sum(w[:len(p)] == p for w in winners), (term, values, p)
                answers[p] = actual
                stats['prefixes'] += 1
                stats['impossible'] += len(p) <= width and actual == 0
                stats['overlong'] += len(p) > width
            return answers[p]

        for p in probes:
            count(p)
        for rank, word in enumerate(winners):
            assert walk(width, count, word, True, True, walks) == (word, rank)
            result, index = walk(width, count, encode(rank), False, True, walks)
            assert (result, index) == (word, rank)
            flags = tuple(result[i] for x in range(n) for i in positions[x])
            chosen = frozenset(decode_slots(n, set(covers), order, flags, recovery))
            assert family[chosen] == result and scores[chosen] == best
            matrix = tuple(e in chosen for e in pairs)
            payload = masked_word(masks, matrix)
            assert walk(width, count, payload, True, True, ranking) == (result, rank)
            sequence = tuple(realize(n, order, set(covers), chosen))
            assert sequence in actual and chosen <= actual[sequence]
            extra = actual[sequence] - chosen
            assert all(weights[e] <= 0 for e in extra)
            recovery['realized'] += 1
            recovery['with additional bumps'] += bool(extra)
            recovery['with extra negative bumps'] += any(weights[e] < 0 for e in extra)
            recovery['with extra zero bumps'] += any(weights[e] == 0 for e in extra)
            recovery['leaf order differs from numbering'] += tuple(labels) != tuple(range(n))
            stats['round trips'] += 1
            stats['nonzero ranks'] += rank > 0


def product_control():
    """A synthetic fork with nontrivial multiplicities on both sides."""
    first = [(False,), (True,)]
    second = [(False, False), (True, False), (True, True)]
    rows = [[(0, w, ()) for w in first], [(1, w, ()) for w in second],
            [(3, (True, False), (0, 1))]]
    words = [a + b + (True, False) for a, b in product(first, second)]
    for size in range(7):
        for p in product(BITS, repeat=size):
            assert evaluate(5, rows, [2], p) == sum(w[:size] == p for w in words)
    print('synthetic product of two and three alternatives, 127 prefixes')


def main():
    product_control()
    stats, walks, recovery, ranking = Counter(), Counter(), Counter(), Counter()
    empty = ('empty',)
    a, b, c = [('leaf', i, i) for i in range(3)]
    ab = ('fork', a, b)
    for term in (empty, a, ('fork', empty, a), ('fork', a, ('leaf', 1, 0))):
        check(term, (0,), stats, walks, recovery, ranking)
    for i, j in ((0, 1), (1, 0)):
        check(('link', i, j, ab), (0, 1, 0), stats, walks, recovery, ranking)
    twins = ('paint', 1, 0, ab)
    for i, j in ((0, 2), (2, 0)):
        check(('link', i, j, ('fork', twins, c)), (2, 1, 0), stats, walks, recovery, ranking)
    chain = ('link', 1, 2, ('fork', ('link', 0, 1, ab), c))
    split = ('link', 1, 2, ('link', 0, 1, ('fork', ('fork', a, c), b)))
    for term in (chain, ('link', 0, 2, chain), split):
        check(term, (0, 1, 2), stats, walks, recovery, ranking)
    # Both sources expose a slot to vertex 3. The forced match 1 -> 3
    # must eliminate 0 -> 3 to recover the two-edge optimum.
    left = ('link', 0, 2, ('fork', a, c))
    right = ('link', 1, 3, ('fork', b, ('leaf', 3, 3)))
    check(('link', 0, 3, ('fork', left, right)), (0, 1, 2, 3), stats, walks, recovery, ranking)
    assert recovery['max changes'] > 0
    for key in ('ties at zero', 'positive ties', 'over 64 bits', 'nonzero ranks',
                'dominated transitions', 'negative transitions at clipped maximum',
                'rows with tied transitions', 'suboptimal passing rows', 'impossible', 'overlong'):
        assert stats[key], key
    assert stats['round trips'] == recovery['realized'] == ranking['runs']
    assert ranking['multiple addresses']
    assert recovery['with extra negative bumps'] and recovery['with extra zero bumps']
    assert recovery['leaf order differs from numbering']
    print('signed optimal selections', dict(sorted(stats.items())))
    print('binary walks', dict(sorted(walks.items())))
    print('slot recovery', dict(sorted(recovery.items())))
    print('row-major ranking', dict(sorted(ranking.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    gc.disable()
    main()
