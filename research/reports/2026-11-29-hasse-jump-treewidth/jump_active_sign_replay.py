"""Finite controls for signed selections on the induced active order.

Enumerate linear extensions of each small order and every subset of
their bumps. Compare sets of selections, so an extension realizing one
selection in several ways cannot affect the count. A separate long-chain
test enumerates only subsets of the usable bumps of its unique extension.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product


NEG = (True, (1, 1))         # -3
POS = (False, (0, 1))        #  2
ZERO = (False, ())
NEG_ZERO = (True, (0, 0, 0))
MISSING = (True, (1,))       # -1 at every pair that was not a cover
POISON = (False, (1,)*40)    # original weights outside the cover relation


@cache
def value(word):
    sign, digits = word
    magnitude = sum(bit << i for i, bit in enumerate(digits))
    assert (not sign or not any(digits)) == ((-magnitude if sign else magnitude) >= 0)
    return -magnitude if sign else magnitude


def closure(n, arcs):
    relation = set(arcs)
    for k in range(n):
        left = [i for i in range(n) if (i, k) in relation]
        right = [j for j in range(n) if (k, j) in relation]
        relation.update(product(left, right))
    return frozenset(relation)


@cache
def covers(n, relation):
    return frozenset((i, j) for i, j in relation if not any(
        (i, k) in relation and (k, j) in relation for k in range(n)))


def subsets(edges):
    for k in range(len(edges)+1):
        yield from map(frozenset, combinations(edges, k))


@cache
def feasible(n, relation):
    """Independent of the rank and interval tests in the Lean draft."""
    cover = covers(n, relation)
    found = set()
    for order in permutations(range(n)):
        at = {v: i for i, v in enumerate(order)}
        if any(at[x] >= at[y] for x, y in relation):
            continue
        bumps = tuple(edge for edge in zip(order, order[1:]) if edge in relation)
        assert set(bumps) <= cover
        found.update(subsets(bumps))
    assert frozenset() in found
    return frozenset(found)


def winners(family, weights):
    scores = {s: sum(value(weights[e]) for e in s) for s in family}
    score = max(scores.values())
    return score, {s for s, weight in scores.items() if weight == score}


def transport(selection, names):
    return frozenset((names[i], names[j]) for i, j in selection)


def induced(relation, names):
    return frozenset((i, j) for i, j in product(range(len(names)), repeat=2)
                     if (names[i], names[j]) in relation)


def retained(n, relation, usable):
    active = sorted({v for e in usable for v in e})
    inactive = sorted(set(range(n))-set(active))
    chosen = []
    for x, y in product(active, repeat=2):
        z = next((v for v in inactive if (x, v) in relation and (v, y) in relation), None)
        if z is not None:
            assert (x, y) in relation
            chosen.append(z)
    # List.dedup retains the last occurrence of each name.
    names = tuple(reversed(dict.fromkeys(reversed(active + chosen))))
    assert set(names) == set(active) | set(chosen)
    assert len(names) <= min(n, len(active) + len(active)**2)
    return active, chosen, names


def prefixes(names, winning, restricted, stats):
    """Use the reduced row-major order on both sides, with false first."""
    old = tuple(product(names, repeat=2))
    new = tuple(product(range(len(names)), repeat=2))

    def report(family, coords):
        words = sorted(tuple(e in selection for e in coords) for selection in family)
        assert len(set(words)) == len(family)
        counts = Counter(word[:i] for word in words for i in range(len(coords)+1))
        for i, word in enumerate(words):
            rank = sum(counts[word[:j]+(False,)] for j, b in enumerate(word) if b)
            assert rank == i
        answers = []
        for i in (*range(len(words)), len(words), len(words)+11):
            idx, prefix = i, ()
            for _ in coords:
                size = counts[prefix+(False,)]
                prefix += (idx >= size,)
                if idx >= size:
                    idx -= size
            if i < len(words):
                assert prefix == words[i]
            answers.append(prefix)
        if coords:
            key = coords[0]
            assert not any(all((key in s) == b for b in (False, True)) for s in family)
        return counts, answers

    counts, answers = report(winning, old)
    assert (counts, answers) == report(restricted, new)
    stats['distinct prefixes'] += len(counts)
    stats['rank round trips'] += len(winning)
    stats['invalid index comparisons'] += 2
    stats['conflict tests'] += bool(old)


def compare(n, relation, weights, stats, chain=False):
    old = covers(n, relation)
    usable = {e for e in old if value(weights[e]) >= 0}
    active, chosen, names = retained(n, relation, usable)
    new = induced(relation, names)
    new_cover = covers(len(names), new)
    index = {v: i for i, v in enumerate(names)}
    projected = {e: weights[(names[e[0]], names[e[1]])] if
                 (names[e[0]], names[e[1]]) in old else MISSING
                 for e in product(range(len(names)), repeat=2)}
    for i, j in product(active, repeat=2):
        assert ((index[i], index[j]) in new_cover) == ((i, j) in old)
    lifted_cover = transport(new_cover, names)
    assert all(value(projected[index[x], index[y]]) == -1 for x, y in lifted_cover-old)
    reduced_usable = {e for e in new_cover if value(projected[e]) >= 0}
    assert transport(usable, index) == reduced_usable
    assert transport(reduced_usable, names) == usable

    if chain:
        assert old == {(x, x+1) for x in range(n-1)}
        # In the unique order, deleting a negative edge strictly improves
        # a selection. All subsets of the other covers are feasible.
        original = set(subsets(usable))
    else:
        original = feasible(n, relation)
    reduced = feasible(len(names), new)
    legal = {s for s in original if s <= usable}
    legal_reduced = {s for s in reduced if s <= reduced_usable}
    assert {transport(s, index) for s in legal} == legal_reduced
    assert {transport(s, names) for s in legal_reduced} == legal
    for s in legal:
        image = transport(s, index)
        assert transport(image, names) == s
        assert sum(value(weights[e]) for e in s) == sum(value(projected[e]) for e in image)

    best, winning = winners(original, weights)
    other, restricted = winners(reduced, projected)
    assert best == other and winning <= legal and restricted <= legal_reduced
    assert {transport(s, index) for s in winning} == restricted
    assert {transport(s, names) for s in restricted} == winning
    assert len(winning) == len(restricted)
    if chosen or not names:
        prefixes(names, winning, restricted, stats)
    stats['instances'] += 1
    stats['empty kernels'] += not names
    stats['strict reductions'] += len(names) < n
    stats['retained witnesses'] += len(names) - len(active)
    stats['repeated witnesses'] += len(chosen) - len(names) + len(active)
    stats['new covers'] += len(lifted_cover - old)
    stats['legal selections'] += len(legal)
    stats['winners'] += len(winning)
    stats['ties'] += len(winning) > 1
    stats['negative zero instances'] += any(weights[e] == NEG_ZERO for e in old)
    stats['most deleted'] = max(stats['most deleted'], n-len(names))
    return names, projected, (best, winning)


def controls(stats):
    # Omitting both inactive names and interval checks allows the whole
    # active two-edge path to be selected despite the competing path.
    for n, arcs in [(4, [(0, 1), (1, 3), (0, 2), (2, 3)]),
                    (5, [(0, 1), (1, 4), (0, 2), (2, 3), (3, 4)])]:
        relation = closure(n, arcs)
        usable = {(0, 1), (1, n-1)}
        weights = {e: POS if e in usable else NEG if e in arcs else POISON
                   for e in product(range(n), repeat=2)}
        names, projected, result = compare(n, relation, weights, stats)
        assert names == (0, 1, n-1, 2)
        assert result == (2, {frozenset([e]) for e in usable})
        active_only = induced(relation, names[:3])
        assert winners(feasible(3, active_only), projected)[0] == 4
        stats['missing witness controls'] += 1
        if n == 5:
            # Discarding the non-cover relation 2<4 when 3 disappears
            # would break the blocking path. Giving the new cover 2<4
            # its old arbitrary matrix weight would also change the optimum.
            missing = closure(4, induced(covers(n, relation), names))
            new = induced(relation, names)
            assert (3, 2) in new - missing and projected[3, 2] == MISSING
            assert winners(feasible(4, missing), projected)[0] == 4
            wrong = {e: weights[names[e[0]], names[e[1]]] for e in projected}
            assert winners(feasible(4, new), wrong)[0] > 4
            stats['non-cover controls'] += 2

    # Relabel to distinguish smallest original name from topological first.
    n = 7
    relation = closure(n, [(4, 3), (3, 0), (4, 5), (5, 1), (1, 0), (4, 6), (6, 0)])
    old = covers(n, relation)
    weights = {e: NEG_ZERO if e in {(4, 3), (3, 0)} else NEG for e in old}
    names, _, result = compare(n, relation, weights, stats)
    assert names == (0, 3, 4, 1) and result[0] == 0 and len(result[1]) == 3

    n = 257
    relation = frozenset(combinations(range(n), 2))
    old = covers(n, relation)
    weights = {e: NEG for e in old}
    assert compare(n, relation, weights, stats, chain=True)[0] == ()
    weights[0, 1] = NEG_ZERO
    weights[n-2, n-1] = POS
    names, _, result = compare(n, relation, weights, stats, chain=True)
    assert names == (0, 1, n-2, n-1, 2) and result[0] == 2 and len(result[1]) == 2


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    totals = Counter()
    for n in range(6):
        orders = {closure(n, arcs) for arcs in subsets(tuple(combinations(range(n), 2)))}
        for relation in orders:
            old = sorted(covers(n, relation))
            totals['natural orders'] += 1
            for words in product((NEG, ZERO, NEG_ZERO, POS), repeat=len(old)):
                compare(n, relation, dict(zip(old, words)), totals)
    controls(totals)
    print('signed active order', dict(sorted(totals.items())))
