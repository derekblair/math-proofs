"""Optimize external type counts on a binary partition.

Independently minimize the peak at a node and the peak sum at siblings.
Compare both subset recurrences with unpruned labelled trees. Construct
named expressions for both witnesses using disjoint colour banks. Check
the resulting graphs with the earlier postorder interpreter. The exact
palette oracle searches expressions independently of the partition.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import prod
from random import Random

from jump_assembly_replay import least, target
from jump_expression_search_replay import clean, interpret
from jump_profiles_replay import covers, orders, rename, shortest


def partition(n, edges):
    """One best split per mask per objective. Keep the first bit on the left."""
    full = (1 << n) - 1
    out = [0] * n
    inc = [0] * n
    for x, y in edges:
        assert x != y
        out[x] |= 1 << y
        inc[y] |= 1 << x
    types, widths, budgets = [()], [0], [1]
    by_node, by_pair = {}, {}
    trials = 0
    for s in range(1, full+1):
        exterior = full ^ s
        rows = {}
        for x in range(n):
            if s & (1 << x):
                rows.setdefault((out[x] & exterior, inc[x] & exterior), []).append(x)
        types.append(tuple(rows.values()))
        first = s & (s-1)
        if first == 0:
            widths.append(1)
            budgets.append(1)
            continue
        best = budget = n+1
        right = first
        while right:
            left = s ^ right
            trial = max(len(rows), widths[left], widths[right])
            if trial < best:
                best, by_node[s] = trial, (left, right)
            pair = max(len(types[left])+len(types[right]), budgets[left], budgets[right])
            if pair < budget:
                budget, by_pair[s] = pair, (left, right)
            right = (right-1) & first
            trials += 1
        widths.append(best)
        budgets.append(budget)
        assert best <= budget <= 2*best
    assert 2*trials == 3**n - 2**(n+1) + 1
    return types, widths[-1], by_node, budgets[-1], by_pair, trials


@cache
def trees(n):
    """Insert each new leaf immediately above any old node, root included."""
    if n < 2:
        return ((frozenset(range(n)),),)
    leaf = frozenset({n-1})
    result = []
    for tree in trees(n-1):
        for node in tree:
            result.append(tuple(c | leaf if node <= c else c for c in tree)
                          + (node, leaf))
    assert len({frozenset(t) for t in result}) == len(result) == prod(range(1, 2*n-2, 2))
    return tuple(result)


@cache
def siblings(tree):
    pairs = []
    for node in tree:
        if len(node) >= 2:
            a, b = (part for part in tree if part < node and node - part in tree)
            pairs.append((a, b))
    return pairs


def brute(n, edges, directions=(0, 1)):
    # Direct adjacency queries on outside vertices, without integer masks.
    values = {}
    for t in trees(n):
        for node in t:
            if node not in values:
                outside = set(range(n)) - node
                values[node] = len({tuple(((x, y), (y, x))[d] in edges
                                          for y in outside for d in directions)
                                    for x in node})
    return (min(max(values[node] for node in t) for t in trees(n)),
            min(max((values[a]+values[b] for a, b in siblings(t)), default=1)
                for t in trees(n)))


def permute(tape, p):
    for op, i, j in tape:
        yield (op, 0 if op == 2 else p[i], p[j] if op in (3, 4) else j)


def compile_tape(types, split, limit, edges, directed, stats):
    """Leave each node's classes numbered from zero in first-vertex order."""
    if len(types) == 1:
        return [(0, 0, 0)]
    bank = range(limit)

    def build(s):
        if s not in split:
            return [(1, 0, types[s][0][0])]
        a, b = split[s]
        left, right = types[a], types[b]
        offset = len(left)
        assert len(types[s]) <= offset + len(right) <= limit
        # Choose one child class per output. Extend this partial assignment
        # to a permutation of both banks, including colours absent at the join.
        parent = {x: i for i, row in enumerate(types[s]) for x in row}
        anchors, dest = {}, {}
        for base, rows in ((0, left), (offset, right)):
            for i, row in enumerate(rows, base):
                label, = {parent[x] for x in row}
                dest[i] = label
                anchors.setdefault(label, i)
        r = len(types[s])
        assert set(anchors) == set(range(r))
        p = {i: label for label, i in anchors.items()}
        spare = [i for i in bank if i not in p]
        p.update(zip(spare, range(r, limit), strict=True))
        assert sorted(p.values()) == list(bank)
        stats['right anchors'] += sum(i >= offset for i in anchors.values())
        stats['full joins'] += len(dest) == limit
        # Apply the permutation to the entire child expressions, including
        # temporary colours. Only the occupied colours must be disjoint.
        tape = list(permute(build(a), p))
        tape.extend(permute(build(b), [p[(i+offset) % limit] for i in bank]))
        tape.append((2, 0, 0))
        for i, xs in enumerate(left):
            for j, ys in enumerate(right, offset):
                forward, = {(x, y) in edges for x in xs for y in ys}
                backward, = {(y, x) in edges for x in xs for y in ys}
                if forward:
                    tape.append((4, p[i], p[j]))
                if directed and backward:
                    tape.append((4, p[j], p[i]))
                assert directed or forward == backward
        for i, label in dest.items():
            if p[i] != label:
                assert p[i] >= r > label
                tape.append((3, p[i], label))
        return tape

    return build(len(types)-1)


def check(n, edges, directed, stats, exact=False):
    types, k, by_node, b, by_pair, trials = partition(n, edges)
    assert max(1, k) <= b <= max(1, 2*k)
    if n <= 5:
        assert (k, b) == brute(n, edges)
        stats['trees'] += len(trees(n))
        stats['brute comparisons'] += 1
    for limit, split in ((max(1, 2*k), by_node), (b, by_pair)):
        tape = compile_tape(types, split, limit, edges, directed, stats)
        assert clean(tape)
        assert interpret(tape, n, limit, directed) == ((0,)*n, edges)
        # At most twice the product of the two child loads in links.
        assert len(tape) <= max(1, 2*n-1 + (n-1)*(limit*limit//2+limit-1))
        stats['instructions'] += len(tape)
        stats['tapes'] += 1
    if exact:
        opt, _ = least(n, directed, edges)
        assert max(1, k) <= opt <= max(1, 2*k)
        assert (b+1)//2 <= opt <= b
        stats['exact minima'] += 1
        stats['node lower tight'] += opt == max(1, k)
        stats['node upper tight'] += opt == max(1, 2*k)
        stats['pair upper tight'] += opt == b
        stats['strict gaps'] += max(1, k) < opt < b
    stats['improvements'] += b < 2*k
    stats['changed splits'] += by_pair != by_node
    stats['graphs'] += 1
    stats['splits'] += trials
    stats['max width'] = max(stats['max width'], k)
    stats['max budget'] = max(stats['max budget'], b)
    return k, b, tape


def hasse(stats):
    for n in range(6):
        labelled = {rename(r, p) for r in orders(n) for p in permutations(range(n))}
        for order in labelled:
            g = covers(n, order)
            u, d = (check(n, target(g, mode), mode, stats, n <= 4)[0]
                    for mode in (False, True))
            assert u <= d <= 2*u
            stats['orientation splits'] += d > u
    assert stats['graphs'] == 8948 and stats['exact minima'] == 486
    assert stats['orientation splits'] and stats['improvements'] and stats['changed splits']


def arbitrary(stats):
    for directed, size in ((False, 5), (True, 4)):
        for n in range(size+1):
            pairs = tuple((permutations if directed else combinations)(range(n), 2))
            for bits in product((False, True), repeat=len(pairs)):
                edges = target(frozenset(e for e, hit in zip(pairs, bits) if hit), directed)
                check(n, edges, directed, stats, n < size)
    assert stats['right anchors'] and stats['full joins']
    rng = Random(77196)
    for n in range(6, 13):
        for directed in (False, True):
            for p in (0.1, 0.5, 0.9):
                pairs = (permutations if directed else combinations)(range(n), 2)
                edges = target(frozenset(e for e in pairs if rng.random() < p), directed)
                check(n, edges, directed, stats)


def controls(stats):
    # This directed three-vertex graph has width and minimum palette two.
    g = frozenset({(0, 1), (1, 0), (1, 2)})
    assert check(3, g, True, stats, True)[0] == least(3, True, g)[0] == 2
    # For the directed four-cycle, rule out palette three by exact search
    # and witness four by the compiled tape. This graph is not a Hasse DAG.
    ring = frozenset((i, (i+1) % 4) for i in range(4))
    assert check(4, ring, True, stats)[:2] == (2, 4)
    assert shortest(4, 3, True, ring) is None
    # A pentagon as an undirected Hasse graph strictly separates both bounds.
    order = frozenset({(0, 1), (1, 2), (0, 2), (3, 2), (3, 4), (0, 4)})
    cycle = target(covers(5, order), False)
    assert cycle == target(frozenset((i, (i+1) % 5) for i in range(5)), False)
    k, b, tape = check(5, cycle, False, stats, True)
    assert (k, b) == (2, 4) and least(5, False, cycle)[0] == 3
    # A missing rectangle must be visible to the independent interpreter.
    at = next(i for i, op in enumerate(tape) if op[0] == 4)
    assert interpret(tape[:at]+tape[at+1:], 5, 4, False)[1] != cycle
    # Sibling load saves a colour on a three-chain. Ignoring either direction
    # incorrectly gives width one and sibling load two.
    path = frozenset({(0, 1), (1, 2)})
    assert check(3, path, True, stats, True)[:2] == (2, 3)
    assert least(3, True, path)[0] == 3
    assert brute(3, path, (0,)) == brute(3, path, (1,)) == (1, 2)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for test in (controls, hasse, arbitrary):
        counts = Counter()
        test(counts)
        print(test.__name__, dict(sorted(counts.items())))
