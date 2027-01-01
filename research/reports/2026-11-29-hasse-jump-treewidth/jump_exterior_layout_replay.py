"""Approximate the minimum palette on an arbitrary list of allowed supports.

The list machine sees every raw mask. Compare its canonical entries with
an enumeration of whole partition trees. Independently optimize ordinary
terms with overlapping palettes, then compile and inspect the winning tree.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_cut_palette_replay import (clean, compile_tape, covers, interpret, orders,
                                     partition, siblings, target, trees)
from jump_exterior_search_replay import restricted
from jump_exterior_span_replay import optimum


def guides(n, masks):
    if n <= 3:
        # Every family of subsets, including the empty family.
        for flags in product((False, True), repeat=len(masks)):
            yield tuple(s for s, include in zip(masks, flags) if include)
    else:
        yield ()
        yield masks
        if n == 4:
            for tree in trees(n):
                yield tuple(tuple(sorted(node)) for node in tree)
    first = tuple(tuple(sorted(node)) for node in trees(n)[0])
    last = tuple(tuple(sorted(node)) for node in trees(n)[-1])
    yield first + last + first
    bad = ((n,), (0, 0), (1, 0), (n, n+1), (n+1, 0, 0))
    yield bad
    yield bad + first + bad
    # Test full-support lookalikes, including doubling the empty list.
    full = tuple(range(n))
    yield first[1:] + (full+(n,), full+full) + bad
    if n >= 2:
        yield masks[:-1] + (full[::-1],) + bad
        yield tuple(s for s in masks if s != (0,)) + bad
        yield tuple(s for s in masks if len(s) != 2) + bad
        yield tuple(s for s in masks if len(s) <= 1 or s[-1]-s[0]+1 == len(s))


@cache
def parts(s, w):
    return tuple(i for i in s if i in w), tuple(i for i in s if i not in w)


def machine(full, guide, count, b):
    """Project each old mask against s. Match both pieces as exact lists."""
    old = ()

    def hit(s, w):
        a, c = parts(s, w)
        return a and c and a in old and c in old and count(a)+count(c) <= b

    for _ in range(len(full)+1):
        old = tuple(s for s in guide if count(s) <= len(full) and
                    (len(s) <= 1 or any(hit(s, w) for w in old)))
        yield old


@cache
def shapes(s):
    """Lift each labelled binary tree to the given increasing support."""
    def lift(node):
        return tuple(s[i] for i in sorted(node))

    for_tree = []
    for tree in trees(len(s)):
        height = max((sum(x in v for v in tree) for x in range(len(s))), default=1)
        nodes = frozenset(map(lift, tree))
        pairs = tuple((lift(a), lift(b)) for a, b in siblings(tree))
        for_tree.append((height, nodes, pairs))
    return for_tree


def exact(n, graph, listed):
    # A support can use distinct names precisely when it admits a parse.
    # Remove dead ends before using the colour-partition oracle.
    live = set()
    for s in sorted(map(frozenset, listed), key=len):
        if len(s) <= 1 or any(a and a < s and s-a in live for a in live):
            live.add(s)
    return optimum(n, graph, live) if frozenset(range(n)) in live else 0


def witness(n, graph, directed, types, pairs, estimate, listed, stats):
    def mask(s):
        return sum(1 << x for x in s)

    split = {mask(a)+mask(b): (mask(a), mask(b)) for a, b in pairs}
    tape = compile_tape(types, split, estimate, graph, directed, stats)
    assert clean(tape)
    assert interpret(tape, n, estimate, directed) == ((0,)*n, graph)
    stack = []
    for op, _, v in tape:
        if op == 0:
            stack.append(())
        elif op == 1:
            stack.append((v,))
        elif op == 2:
            stack.append(tuple(sorted(stack.pop()+stack.pop())))
        assert stack[-1] in listed
    assert stack == [tuple(range(n))]
    stats['tapes'] += 1
    stats['instructions'] += len(tape)


def compare(n, graph, directed, stats):
    full = tuple(range(n))
    masks = tuple(s for j in range(n+1) for s in combinations(full, j))
    types = partition(n, graph)[0]

    @cache
    def count(s):
        outside = [j for j in full if j not in s]
        return len({(tuple(j for j in outside if (x, j) in graph),
                     tuple(j for j in outside if (j, x) in graph)) for x in s})

    # The oracle uses integer masks and the unpruned sibling pairs.
    load = {s: len(types[sum(1 << x for x in s)]) for s in masks}
    assert all(load[s] == count(s) for s in masks)
    catalogue = {s: [(max((load[a]+load[b] for a, b in pairs), default=0),
                      height, nodes, pairs) for height, nodes, pairs in shapes(s)]
                 for s in masks}
    for guide in guides(n, masks):
        listed = set(guide).intersection(masks)
        feasible = {s: [(cost, depth, pairs) for cost, depth, nodes, pairs in catalogue[s]
                        if nodes <= listed] for s in listed}
        candidates = feasible.get(full, [])
        results = []
        for b in range(n+1):
            depths = {s: min((depth for cost, depth, _ in choices if cost <= b),
                             default=n+2) for s, choices in feasible.items()}
            for j, bank in enumerate(machine(full, guide, count, b), 1):
                assert tuple(s for s in bank if s in listed) == tuple(
                    s for s in guide if s in listed and depths[s] <= j)
                stats['rounds'] += 1
                stats['noncanonical records'] += sum(s not in listed for s in bank)
            results.append(full in bank)
            assert results[-1] == any(cost <= b for cost, _, _ in candidates)
            stats['budgets'] += 1
        estimate = max(1, results.index(True)) if results[-1] else 0
        k = exact(n, graph, listed)
        assert (estimate == 0) == (k == 0)
        if n <= 3:
            allow = set(map(frozenset, listed))
            old = next((i for i in range(1, max(1, n)+1)
                        if restricted(n, i, directed, graph, allow) is not None), 0)
            assert k == old
            stats['inverse searches'] += 1
        if estimate:
            assert k <= estimate <= 2*k
            cost, _, pairs = min(candidates)
            assert estimate == max(1, cost)
            witness(n, graph, directed, types, pairs, estimate, listed, stats)
            stats['tight upper'] += estimate == 2*k
            stats['strict overestimates'] += estimate > k
        else:
            assert not candidates
            stats['failures'] += 1
        stats['duplicate guides'] += len(guide) != len(set(guide))
        stats['malformed guides'] += listed != set(guide)
        stats['guides'] += 1
    count.cache_clear()
    stats['readings'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    stats = Counter()
    for n in range(6):
        for order in orders(n):
            for directed in (False, True):
                compare(n, target(covers(n, order), directed), directed, stats)
    assert stats['readings'] == 816 and stats['tight upper']
    assert stats['noncanonical records'] and stats['failures'] and stats['tapes']
    print('guided estimates', dict(sorted(stats.items())))
