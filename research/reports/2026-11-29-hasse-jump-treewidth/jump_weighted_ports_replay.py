"""Compare weighted port tables with permutations and all subsets of their bumps.

Each column solves one independent maximization. Sharing the report operations
across columns lets the replay exercise many weight matrices per expression.
As in the sparse replay we skip unsupported panels, failed capacity checks and
open root flags. On three vertices we restrict requests to arcs of the final
presentation. This leaves shortcuts for the four layers to reject at the root.
"""

import gc
from collections import Counter
from itertools import permutations, product

from jump_annotation_cuts_replay import subsets
from jump_annotation_program_replay import pack, unpack
from jump_annotation_sparse_replay import (
    BITS, accept, capacity, closed, initial, merge, splice, tag, update,
)
from jump_annotation_words_replay import named
from jump_automatic_replay import closure, realize
from jump_required_subsets_signed_replay import cover_reduction


def table(term, weights, stats, terminal=True, allowed=None):
    rows = {}
    zero = (0,) * len(weights)

    def put(state, slots, scores):
        if not capacity(state):
            return
        slots = tuple(sorted(slots))
        # Distinct vertices with one label may expose opposite directions.
        flags = {(i, out) for i, inc, send in state[0][0]
                 for out, used in enumerate((inc, send)) if used}
        assert len(slots) == len(flags) and {(i, d) for i, d, _ in slots} == flags
        key = pack(state), slots
        if key in rows:
            stats['merged candidates'] += 1
            stats['unequal scores at merge'] += rows[key] != scores
            scores = tuple(map(max, rows[key], scores))
        rows[key] = scores

    match term:
        case ('empty',):
            put(initial(), (), zero)
        case ('leaf', x, i):
            for inc, out in product(BITS, repeat=2):
                slots = [(i, d, x) for d, used in enumerate((inc, out)) if used]
                put(initial((i, inc, out)), slots, zero)
        case ('fork', left, right):
            ls = table(left, weights, stats, False, allowed)
            rs = table(right, weights, stats, False, allowed)
            for ((a, u), first), ((b, v), second) in product(ls.items(), rs.items()):
                ids = {(s, i, d): x for s, arm in enumerate((u, v)) for i, d, x in arm}
                live = {(s, i, j): ((s, i, 1), (t, j, 0))
                        for s, i, d in ids for t, j, e in ids if s != t and d and not e}
                if allowed is not None:
                    live = {cell: (p, q) for cell, (p, q) in live.items()
                            if (ids[p], ids[q]) in allowed}
                tagged = None
                for req in subsets(live):
                    consumed = {p for cell in req for p in live[cell]}
                    if terminal and len(consumed) != len(ids):
                        continue
                    if tagged is None:
                        tagged = merge(tag(unpack(a), False), tag(unpack(b), True))
                    state, supported = splice(tagged, req)
                    assert supported and (not terminal or closed(state))
                    # Charge only at the separating fork, even if the link is above it.
                    fresh = [(ids[p], ids[q]) for p, q in map(live.__getitem__, req)]
                    scores = tuple(x + y + sum(w[e] for e in fresh)
                                   for x, y, w in zip(first, second, weights))
                    remaining = [(i, d, x) for (s, i, d), x in ids.items()
                                 if (s, i, d) not in consumed]
                    put(state, remaining, scores)
                    stats['both panels active'] += len({s for s, _, _ in req}) == 2
        case (op, i, j, child):
            assert op in ('link', 'paint')

            def paint(k):
                return j if op == 'paint' and k == i else k

            for (data, slots), scores in table(child, weights, stats, terminal, allowed).items():
                state = unpack(data)
                used = state[0][0]
                rename = {c: (paint(c[0]), *c[1:]) for c in used}
                arcs = {(x, y) for x, y in product(used, repeat=2)
                        if op == 'link' and x[0] == i and y[0] == j}
                put(update(state, rename, insert_d=arcs),
                    [(paint(k), d, x) for k, d, x in slots], scores)
        case _:
            raise ValueError(term)

    stats['stored rows'] += len(rows)
    stats['extra keys from names'] += len(rows) - len({data for data, _ in rows})
    return rows


def check(term, stats):
    labels, arcs, _ = named(term, (), set())
    n = len(labels)
    pairs = tuple(product(range(n), repeat=2))
    assert set(labels) == set(range(n))
    order = closure(n, arcs)
    covers = set(cover_reduction(n, arcs))
    # A shortcut with huge weight must never earn a score.
    matrices = []
    cases = []
    for values in product((-7, 0, 2, 2**96 + 3), repeat=len(covers)):
        signed = dict(zip(sorted(covers), values))
        clipped = {e: max(0, signed.get(e, 2**128)) for e in pairs}
        refined = {e: (clipped[e] << len(pairs)) + (1 << i) for i, e in enumerate(pairs)}
        matrices.extend((clipped, refined))
        cases.append((signed, clipped))
    best = (0,) * len(matrices)
    root = table(term, matrices, stats, allowed=arcs if n == 3 else None)
    for (data, slots), scores in root.items():
        state = unpack(data)
        assert closed(state) == (not slots)
        if not slots and accept(state):
            best = tuple(map(max, best, scores))
            stats['passing rows'] += 1

    # The independent side uses consecutive pairs in literal linear extensions.
    actual = {}
    for seq in permutations(range(n)):
        if all(seq.index(x) < seq.index(y) for x, y in arcs):
            actual[seq] = arcs.intersection(zip(seq, seq[1:]))
    possible = {s for bump_set in actual.values() for s in subsets(bump_set)}
    stats['terms'] += 1
    for (signed, clipped), value, refined in zip(cases, best[::2], best[1::2]):
        # Break ties by testing the last entry of the ordered pair list first.
        winner = max(actual.values(), key=lambda s: (
            sum(clipped[e] for e in s), tuple(e in s for e in reversed(pairs))))
        assert value == sum(clipped[e] for e in winner)
        selected = {e for i, e in enumerate(pairs) if refined >> i & 1}
        assert refined >> len(pairs) == value and selected == winner
        witness = tuple(realize(n, order, covers, selected))
        assert actual[witness] == selected
        trimmed = frozenset(e for e in selected if signed[e] >= 0)
        assert trimmed in possible and sum(signed[e] for e in trimmed) == value
        assert value == max(sum(signed[e] for e in s) for s in possible)
        stats['weight matrices'] += 1
        stats['trimmed proper subsets'] += trimmed != selected
        stats['over 64 bits'] += value.bit_length() > 64
    return best


def register_controls():
    """In the no-pair branch, only the two capacity tests can discard choices."""
    total = 0
    for k, m in product(range(1, 4), range(5)):
        vacant = (None,)*(2*k)
        rows = {vacant}
        for j, i in product(reversed(range(m)), reversed(range(k))):
            fresh = set()
            for row in rows:
                for flags in product(BITS, repeat=2):
                    out = list(row)
                    positions = [2*i+d for d in range(2) if flags[d]]
                    if all(out[p] is None for p in positions):
                        for p in positions:
                            out[p] = j
                        fresh.add(tuple(out))
            rows = fresh
        assert rows == set(product([None, *range(m)], repeat=2*k))
        total += len(rows)
    return total


def main():
    stats = Counter()
    stats['register patterns'] = register_controls()
    a, b, c = [('leaf', i, i) for i in range(3)]
    ab = ('fork', a, b)
    check(('empty',), stats)
    check(a, stats)
    check(('fork', ('empty',), a), stats)
    check(('fork', a, ('leaf', 1, 0)), stats)
    for i, j in ((0, 1), (1, 0)):
        check(('link', i, j, ab), stats)
    # Reverse both weights on the two twin edges. Keeping just one endpoint
    # at the paint would lose an optimum in at least one of the two trials.
    twins = ('paint', 1, 0, ab)
    twin_rows = table(twins, [{(i, j): 0 for i, j in product(range(2), repeat=2)}],
                      Counter(), False)
    assert len({slots for data, slots in twin_rows if not unpack(data)[0][3]}) == 3**2
    for d in BITS:
        exposed = {(data, x) for (data, slots) in twin_rows for i, side, x in slots
                   if len(slots) == 1 and i == 0 and side == d and not unpack(data)[0][3]}
        assert len({data for data, _ in exposed}) == 1
        assert {x for _, x in exposed} == {0, 1}
    for i, j in ((0, 2), (2, 0)):
        check(('link', i, j, ('fork', twins, c)), stats)
    chain = ('link', 1, 2, ('fork', ('link', 0, 1, ab), c))
    assert check(chain, stats) == check(('link', 0, 2, chain), stats)
    # The middle vertex opens both directions at one fork.
    split = ('link', 1, 2, ('link', 0, 1, ('fork', ('fork', a, c), b)))
    both = stats['both panels active']
    check(split, stats)
    assert stats['both panels active'] > both
    assert stats['unequal scores at merge'] and stats['both panels active']
    assert stats['trimmed proper subsets'] and stats['over 64 bits']
    print('weighted port tables', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    gc.disable()  # The nested immutable reports are acyclic.
    main()
