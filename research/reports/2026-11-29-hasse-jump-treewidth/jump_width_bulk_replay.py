"""Insert a whole private set at a guide leaf, testing one target profile.

Only the boundary and the private vertices at this leaf are present.
Compare against ordinary single introductions followed by all private
forgets. The two methods need only agree after upward closure on loads.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from random import Random

from jump_width_completion_replay import accepts, exact_width
from jump_width_loads_replay import below
from jump_width_profiles_replay import bits, forget, mark, shape, subsets, support, typical


def components(mask, adj):
    while mask:
        part = todo = mask & -mask
        while todo:
            bit = todo & -todo
            todo ^= bit
            add = adj[bit] & mask & ~part
            part |= add
            todo |= add
        yield part
        mask ^= part


def attachments(boundary, private, edges, cap):
    """Guess the private names meeting the retained tree. Test the others."""
    adj = {b: 0 for b in bits(boundary | private)}
    for x, y in edges:
        adj[x] |= y
        adj[y] |= x
    for on in subsets(private, 0):
        live = boundary | on
        required = {b: adj[b] & live for b in bits(live)}
        for component in components(private ^ on, adj):
            contacts = 0
            for b in bits(component):
                contacts |= adj[b] & live
            # Every contact must occur at the same attachment. Complete
            # it to a clique both in the off-tree piece and on the tree.
            for b in bits(contacts):
                required[b] |= contacts ^ b
            piece = frozenset(bits(component | contacts))
            inside = frozenset((x, y) for x, y in edges if x in piece and y in piece)
            clique = frozenset(combinations(bits(contacts), 2))
            if not accepts(piece, inside | clique, cap-1):
                break
        else:
            yield on, required


def placement(target, boundary, on, required, *, repeat=True):
    """Three locations per private name: here, strictly below, or outside."""
    live = boundary | on

    def extend(mask, load, children):
        # At the current position the entire boundary mask is prescribed.
        for states in product(*children):
            for here in subsets(on, 0):
                if here.bit_count() > load:
                    continue
                root = total = mask | here
                for child, seen in states:
                    # Root and descendant occurrences require a child
                    # occurrence. Two child subtrees require the root.
                    if root & seen & ~child or total & seen & ~root:
                        break
                    # No required edge can join two disjoint subtrees on
                    # opposite sides. Every disjoint pair has such a cut.
                    if any(required[b] & ~seen for b in bits(seen & ~root)):
                        break
                    total |= seen
                else:
                    yield root, total

    def group(row):
        mask, word, kids = row
        assert kids or len(word) == 1
        children = tuple(group(c) for c in kids)
        for load in reversed(word):
            states = set(extend(mask, load, children))
            if repeat and kids:
                # Repeat this target entry above the last copy. A terminal
                # group is a single highest occurrence and never expands.
                fresh = states
                while fresh:
                    fresh = set(extend(mask, load, (fresh,))) - states
                    states.update(fresh)
            children = (states,)
        return states

    return any(seen == live for _, seen in group(target))


def sequential(vertices, edges, cap):
    """Old profile procedure. A connected-first order keeps the replay small."""
    rows = {(0, (0,), ())}
    seen = 0
    while vertices:
        def need(v):
            return sum(x ^ y ^ v for x, y in edges if v in (x, y)) & seen
        bit = max(bits(vertices), key=lambda v: need(v).bit_count())
        neighbours = need(bit)
        rows = {u for row in rows for u in mark(row, bit, neighbours, cap)}
        seen |= bit
        vertices ^= bit
    return rows


def fits(row, target):
    # Caller groups by shape before comparing the load words.
    return below(row[1], target[1]) and all(
        fits(a, b) for a, b in zip(row[2], target[2]))


@cache
def words(room):
    # Generate all reduced words up to the typical length bound.
    layer = [()]
    result = []
    for _ in range(2*room+1):
        layer = [w + (x,) for w in layer for x in range(room+1)
                 if typical(w + (x,)) == w + (x,)]
        result.extend(layer)
    return result


def propose(tree, cap, choice, rng):
    mask, _, kids = tree
    room = cap - mask.bit_count()
    if choice < 2:
        word = (room * choice,)
    elif kids:
        word = rng.choice(words(room))
    else:
        word = (rng.randrange(room+1),)
    return mask, word, tuple(propose(c, cap, choice, rng) for c in kids)


def check(n, pairs, cap, sizes, stats, rng):
    vertices = (1 << n)-1
    edges = frozenset((1 << x, 1 << y) for x, y in pairs)
    old = sequential(vertices, edges, cap)
    assert bool(old) == (exact_width(n, pairs) < cap)
    for size in sizes:
        boundary = (1 << size)-1
        private = vertices ^ boundary
        reference = old
        for b in bits(private):
            reference = {forget(t, b) for t in reference}
        by_shape = defaultdict(list)
        for row in reference:
            by_shape[shape(row)].append(row)
        empty = sequential(boundary, edges, cap)
        assert by_shape.keys() <= {shape(t) for t in empty}
        targets = reference | {propose(t, cap, i, rng) for t in sorted(empty)
                               for i in range(8)}
        options = list(attachments(boundary, private, edges, cap))
        stats['leaf trials'] += 1
        stats['reference rows'] += len(reference)
        stats['off-tree failures'] += (1 << private.bit_count()) - len(options)
        for target in sorted(targets):
            assert support(target) == boundary
            expected = any(fits(t, target) for t in by_shape[shape(target)])
            result = any(placement(target, boundary, *option) for option in options)
            assert result == expected, (n, pairs, cap, size, target, result)
            stats['targets'] += 1
            stats['accepted' if result else 'rejected'] += 1
            stats['accepted beyond reference'] += result and target not in reference
            stats['fork roots'] += len(target[2]) == 2


def controls():
    # On the four-edge path both ends are fixed to different terminal
    # regions. Two copies of the empty middle mask suffice, one does not.
    edges = {(1, 4), (4, 8), (8, 16), (2, 16)}
    row = (1, (1,), ((0, (2,), ((2, (1,), ()),)),))
    options = list(attachments(3, 28, edges, 2))
    assert [on for on, req in options if placement(row, 3, on, req)] == [28]
    assert not any(placement(row, 3, *opt, repeat=False) for opt in options)
    # A private common neighbour off the tree forces its two contacts to
    # meet there. The filled triangle alone fits in the width-two budget.
    edges = {(1, 4), (2, 4)}
    off = dict(attachments(3, 4, edges, 3))[0]
    assert not placement((1, (0,), ((2, (0,), ()),)), 3, 0, off)
    assert placement((3, (0,), ()), 3, 0, off)
    assert 0 not in dict(attachments(3, 4, edges, 2))
    print('controls passed: repeated middle mask, common attachment, filled width')


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    rng = Random(19693)
    small = Counter()
    for n in range(4):
        pairs = tuple(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            for cap in (1, 2, 3):
                check(n, edges, cap, range(min(n, 2)+1), small, rng)
    print('all graphs through three, initial boundaries through two, budgets 0 to 2',
          dict(sorted(small.items())))
    extra = Counter()
    for n, edges, cap in (
            (4, [(0, 2), (1, 2), (1, 3)], 2),
            (4, [(0, 2), (1, 2), (1, 3), (0, 3)], 3),
            (4, list(combinations(range(4), 2)), 3),
            (5, [(0, 2), (2, 3), (3, 4), (1, 4)], 2),
            (5, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)], 3)):
        check(n, edges, cap, range(4), extra, rng)
    assert extra['off-tree failures'] and extra['fork roots']
    assert extra['accepted beyond reference'] and extra['rejected']
    print('paths, square, clique and biclique, initial boundaries through three',
          dict(sorted(extra.items())))
    controls()


if __name__ == '__main__':
    main()
