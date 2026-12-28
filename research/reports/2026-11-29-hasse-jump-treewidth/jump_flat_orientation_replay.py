"""Orient a height-two Hasse expression by swapping link operands only.

Check the two postorder evaluations after every instruction, including
links adding no edges. Compare minimum lengths at fixed palettes and
both binary partition objectives independently of the orientation pass.
"""

from collections import Counter
from functools import cache
from itertools import permutations, product

from jump_assembly_replay import least, target
from jump_cut_palette_replay import compile_tape, partition
from jump_expression_search_replay import clean, interpret, subsets
from jump_grid_replay import blocks, diagram, tape as grid_tape
from jump_orientation_tape_replay import execute
from jump_profiles_replay import covers, orders, rename, shortest


def orient(tape, arcs):
    """Only the current frame supplies endpoints, even inside the right child."""
    stack, result = [], []
    for op, i, j in tape:
        if op == 0:
            stack.append({})
        elif op == 1:
            stack.append({j: i})
        elif op == 2:
            right = stack.pop()
            stack[-1].update(right)
        elif op == 3:
            stack[-1] = {x: j if c == i else c for x, c in stack[-1].items()}
        else:
            assert op == 4
            top = stack[-1]
            if any(top.get(y) == j and top.get(x) == i for y, x in arcs):
                i, j = j, i
        result.append((op, i, j))
    assert len(stack) == 1
    return tuple(result)


def flat(arcs):
    return {x for x, _ in arcs}.isdisjoint(y for _, y in arcs)


def check(n, arcs, k, tape, stats):
    assert flat(arcs) and clean(tape)
    output = orient(tape, arcs)
    undirected, directed = [], []
    for old, new in zip(tape, output, strict=True):
        op, i, j = old
        if op == 4:
            colours, edges = undirected[-1]
            pairs = {(x, y) for x, a in colours.items() if a == i
                     for y, b in colours.items() if b == j}
            reverse = {(y, x) for x, y in pairs}
            assert pairs <= arcs or reverse <= arcs
            assert new == ((4, j, i) if pairs and reverse <= arcs else old)
            stats['links'] += 1
            stats['swaps'] += old != new
            stats['empty links'] += not pairs
            stats['redundant links'] += bool(pairs) and pairs <= edges
            stats['partial overlaps'] += bool(pairs & edges) and bool(pairs - edges)
        else:
            assert new == old
        execute(undirected, old, k, False)
        execute(directed, new, k, True)
        a, edges = undirected[-1]
        b, got = directed[-1]
        assert a == b and got <= arcs and edges == target(got, False)
    assert len(undirected) == len(directed) == 1
    assert set(a) == set(range(n)) and got == arcs
    assert orient(output, arcs) == output
    stats['tapes'] += 1
    stats['instructions'] += len(tape)
    return output


@cache
def literal(names, size):
    """All two-colour terms of the given size and exact support."""
    if size == 1:
        if not names:
            return [((0, i, 0),) for i in range(2)]
        if len(names) == 1:
            x, = names
            return [((1, i, x),) for i in range(2)]
        return []
    unary = [(3, i, j) for i, j in product(range(2), repeat=2)] + [(4, 0, 1), (4, 1, 0)]
    result = [t + (op,) for t in literal(names, size-1) for op in unary]
    for left in subsets(names):
        for s in range(1, size-1):
            result.extend(a+b+((2, 0, 0),) for a in literal(left, s)
                          for b in literal(names-left, size-1-s))
    return result


def exhaustive(stats):
    for n in range(3):
        for size in range(1, 6):
            terms = literal(frozenset(range(n)), size)
            assert len(terms) == len(set(terms))
            for tape in terms:
                _, edges = interpret(tape, n, 2, False)
                stats['expressions'] += 1
                if not edges:
                    check(n, frozenset(), 2, tape, stats)
                else:
                    assert edges == {(0, 1), (1, 0)}
                    for edge in edges:
                        check(n, frozenset({edge}), 2, tape, stats)
    literal.cache_clear()
    assert stats['expressions'] == 11080 and stats['tapes'] == 11248
    assert stats['swaps'] and stats['empty links'] and stats['redundant links']


def compare_lengths(n, arcs, symmetric, stats):
    best = None
    for k in range(1, 4):
        source = shortest(n, k, False, symmetric)
        direct = shortest(n, k, True, arcs)
        stats['palette tests'] += 1
        assert (source is None) == (direct is None)
        if source is not None:
            best = best or k
            assert len(source) == len(direct)
            assert interpret(direct, n, k, False)[1] == symmetric
            check(n, arcs, k, source, stats)
            stats['length comparisons'] += 1
    assert best is not None
    stats['minimum comparisons'] += 1


def labelled(stats):
    for n in range(6):
        relations = {rename(r, p) for r in orders(n) if flat(r)
                     for p in permutations(range(n))}
        for arcs in relations:
            assert covers(n, arcs) == arcs
            symmetric = target(arcs, False)
            plans = partition(n, symmetric)
            # In particular compare every occupied row class at every cut,
            # both minima and the fixed first minimizer for each subset.
            assert partition(n, arcs) == plans
            groups, d, by_node, b, by_pair, _ = plans
            stats['orders'] += 1
            stats['cuts'] += len(groups)
            for k, split in ((max(1, 2*d), by_node), (b, by_pair)):
                source = compile_tape(groups, split, k, symmetric, False, Counter())
                check(n, arcs, k, source, stats)
            if n <= 4:
                compare_lengths(n, arcs, symmetric, stats)
    assert stats['orders'] == 946 and stats['cuts'] == 28423
    assert stats['minimum comparisons'] == 105 and stats['length comparisons'] == 191


def supplied(stats):
    # A reverse link followed by a larger forward rectangle, then a
    # completely redundant reverse link. The last paint mixes the two sides.
    complete = frozenset(product((0, 1), (2, 3)))
    tape = [(1, 0, 0), (1, 1, 2), (2, 0, 0), (4, 1, 0),
            (1, 0, 1), (1, 1, 3), (2, 0, 0), (2, 0, 0),
            (4, 0, 1), (4, 1, 0), (3, 1, 0), (4, 1, 0)]
    check(4, complete, 2, tape, stats)
    assert stats['partial overlaps'] == stats['redundant links'] == 1
    # The two child frames reuse the same colours in opposite directions.
    pair = [(1, 0, 0), (1, 1, 1), (2, 0, 0), (4, 0, 1),
            (1, 0, 2), (1, 1, 3), (2, 0, 0), (4, 0, 1), (2, 0, 0)]
    got = check(4, frozenset({(1, 0), (2, 3)}), 2, pair, stats)
    assert got[3] == (4, 1, 0) and got[7] == (4, 0, 1)
    # Reverse all links of supplied linear expressions, including those
    # whose old bank is still empty at the first step.
    for q, n in ((0, 2), (1, 0), (1, 3), (2, 2), (3, 1)):
        arcs = diagram(n, q)
        tape = [(op, j, i) if op == 4 else (op, i, j) for op, i, j in grid_tape(q, n+1)]
        check(2*blocks(q)*(n+1), arcs, 4*blocks(q)+1, tape, stats)


def height_three():
    order = frozenset({(0, 1), (1, 2), (0, 2)})
    arcs = covers(3, order)
    symmetric = target(arcs, False)
    tape = [(1, 0, 0), (1, 0, 2), (2, 0, 0), (1, 1, 1), (2, 0, 0), (4, 0, 1)]
    assert interpret(tape, 3, 2, False)[1] == symmetric
    attempted = orient(tape, arcs)
    assert attempted[-1] == (4, 1, 0)
    assert interpret(attempted, 3, 2, True)[1] == {(1, 0), (1, 2)} != arcs
    assert least(3, False, symmetric)[0] == 2 and least(3, True, arcs)[0] == 3
    for graph, expected in ((symmetric, (1, 2)), (arcs, (2, 3))):
        _, d, _, b, _, _ = partition(3, graph)
        assert (d, b) == expected


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    height_three()
    print('Swap failed on three-chain with minimum palettes 2 and 3, cuts (1, 2) and (2, 3)')
    for test in (supplied, exhaustive, labelled):
        counts = Counter()
        test(counts)
        print(test.__name__, dict(sorted(counts.items())))
