"""Exact palettes with one saturated expression per partial colouring.

Compare all surviving keys with a closure on concrete coloured graphs.
For small inputs also generate and interpret the full ordered candidate
pool, comparing the tapes (including ties and vacuous links) each round.
"""

from collections import Counter
from itertools import permutations, product

from jump_assembly_replay import target
from jump_cut_palette_replay import partition
from jump_expression_search_replay import concrete, interpret, literal_pool, subsets
from jump_profiles_replay import covers, orders, rename


def induced(graph, c):
    return frozenset((x, y) for x, y in graph if c[x] >= 0 and c[y] >= 0)


def literal(n, k, directed, graph, bank, cap, stats):
    # The first coordinate varies fastest in the key enumeration.
    previous = [bank[c] for c in sorted(bank, key=lambda a: a[::-1])]
    result = {}
    total = 0
    for tape in literal_pool(n, k, previous):
        total += 1
        parsed = interpret(tape, n, k, directed)
        if parsed is None:
            continue
        c, _ = parsed
        labels = [[x for x in range(n) if c[x] == i] for i in range(k)]
        # In postorder the outermost link in Term.links appears last.
        links = tuple((4, i, j) for i, j in permutations(range(k), 2)
                      if all((x, y) in graph for x in labels[i] for y in labels[j]))
        tape += links[::-1]
        if len(tape) > cap or interpret(tape, n, k, directed) != (c, induced(graph, c)):
            continue
        if c not in result or len(tape) < len(result[c]):
            result[c] = tape
        elif len(tape) == len(result[c]) and tape != result[c]:
            stats['tied tapes'] += 1
    m = len(bank)
    assert total == k*(n+1) + 2*k*k*m + m*m
    stats['literal candidates'] += total
    stats['literal rounds'] += 1
    return result


def rules(n, k, graph):
    """Inverse fork test. An edge in a forbidden rectangle must be internal."""
    out = {}
    for row in product(range(-1, k), repeat=n):
        c = row[::-1]
        forbidden = {(c[x], c[y]) for x in range(n) for y in range(n)
                     if (x, y) not in graph}
        links = tuple((4, i, j) for i, j in permutations(range(k), 2)
                      if (i, j) not in forbidden)[::-1]
        internal = [(x, y) for x, y in induced(graph, c) if (c[x], c[y]) in forbidden]
        support = frozenset(x for x in range(n) if c[x] >= 0)
        forks = []
        for left in subsets(support):
            if not left or left == support:
                continue
            if any((x in left) != (y in left) for x, y in internal):
                continue
            a = tuple(i if x in left else -1 for x, i in enumerate(c))
            b = tuple(-1 if x in left else i for x, i in enumerate(c))
            forks.append((a, b))
        # For fixed c and a the complementary child is unique.
        forks.sort(key=lambda pair: pair[0][::-1])
        out[c] = (links, forks)
    assert len(out) == (k+1)**n
    return out


def step(n, k, table, bank, cap):
    """Keep the first shortest passing tape at each key in pool order."""
    best = {}

    def offer(c, raw):
        tape = raw + table[c][0]
        if len(tape) <= cap and (c not in best or len(tape) < len(best[c])):
            best[c] = tape

    if k:
        offer((-1,)*n, ((0, 0, 0),))
    for x, i in product(range(n), range(k)):
        offer(tuple(i if y == x else -1 for y in range(n)), ((1, i, x),))
    # The previous graph already equals the target on its support.
    # A legal link that passes can only repeat an existing edge. Like
    # a no-op paint or empty fork it loses to regenerating the old key.
    for i, j in permutations(range(k), 2):
        for c in table:
            if c in bank and i in c:
                offer(tuple(j if t == i else t for t in c), bank[c]+((3, i, j),))
    for c, (_, forks) in table.items():
        for a, b in forks:
            if a in bank and b in bank:
                offer(c, bank[a] + bank[b] + ((2, 0, 0),))
    assert all(c in best and len(best[c]) <= len(tape) for c, tape in bank.items())
    return best


def trial(n, k, directed, graph, stats, full):
    rounds = n*n + 3*n + 1
    cap = rounds*(1+k*k)
    table = rules(n, k, graph)
    bank = {}
    for _ in range(rounds):
        new = step(n, k, table, bank, cap)
        if full:
            assert new == literal(n, k, directed, graph, bank, cap, stats)
        stats['rounds'] += 1
        if new == bank:
            break
        bank = new
    # Concrete closure records arbitrary intermediate graphs, including
    # incomplete rectangles. Compare every key, even for failing palettes.
    oracle = concrete(n, k, directed, allowed=graph)
    expected = {c for c, costs in oracle.items() if induced(graph, c) in costs}
    assert bank.keys() == expected
    for c, costs in oracle.items():
        edges = induced(graph, c)
        if c in bank:
            assert interpret(bank[c], n, k, directed) == (c, edges)
            assert costs[edges] <= len(bank[c])
        # A concrete graph may still lack edges supplied by future links.
        # Some future works iff adding every safe rectangle works.
        available = {(i, j) for _, i, j in table[c][0]}
        supplied = {(x, y) for x, y in edges if (c[x], c[y]) in available}
        for partial, length in costs.items():
            if partial | supplied == edges:
                assert c in bank and len(bank[c]) <= length*(1+k*k)
                stats['completable proper subgraphs'] += partial != edges
    stats['palette trials'] += 1
    stats['keys'] += len(table)
    stats['witnesses'] += len(bank)
    return min((bank[c] for c in table if c in bank and -1 not in c), key=len, default=None)


def shared(tape):
    """Count unions sharing an occupied colour in a valid postorder tape."""
    stack, count = [], 0
    for op, i, j in tape:
        if op in (0, 1):
            stack.append({i} if op else set())
        elif op == 2:
            a, b = stack.pop(), stack.pop()
            count += bool(a & b)
            stack.append(a | b)
        elif op == 3 and i in stack[-1]:
            stack[-1] = (stack[-1] - {i}) | {j}
    assert len(stack) == 1
    return count


def compare(n, graph, directed, stats, full=False):
    assert all(x != y for x, y in graph)
    assert directed or graph == target(graph, False)
    for k in range(n+2):
        tape = trial(n, k, directed, graph, stats, full)
        if tape:
            stats['minima'] += 1
            stats['shared winners'] += bool(shared(tape))
            return k, tape
    raise AssertionError('No expression at the upper endpoint')


def controls(stats):
    # Both sides use colour 0. The cross edge 0 -> 2 would also add
    # 1 -> 2 inside the right child. Only the second graph permits it.
    c = (0, 0, 1)
    split = ((0, -1, -1), (-1, 0, 1))
    for d in (False, True):
        bad = target(frozenset({(0, 2)}), d)
        good = target(frozenset({(0, 2), (1, 2)}), d)
        assert split not in rules(3, 2, bad)[c][1]
        assert split in rules(3, 2, good)[c][1]
        assert trial(3, 2, d, bad, stats, True)
        assert trial(3, 2, d, good, stats, True)
    # The undirected pentagon needs a shared bank at the optimum.
    order = frozenset({(0, 1), (1, 2), (0, 2), (3, 2), (3, 4), (0, 4)})
    graph = target(covers(5, order), False)
    assert partition(5, graph)[1:4:2] == (2, 4)
    k, tape = compare(5, graph, False, stats)
    assert k == 3 and shared(tape)
    stats['pentagon length'] = len(tape)
    # Saturation includes vacuous links. There is no shortest-length
    # guarantee even on an empty graph with two available colours.
    assert len(trial(0, 2, True, frozenset(), stats, True)) == 3


def hasse(stats):
    for n in range(5):
        labelled = {rename(r, p) for r in orders(n) for p in permutations(range(n))}
        for order in labelled:
            edges = covers(n, order)
            widths = [compare(n, target(edges, d), d, stats, n <= 3)[0]
                      for d in (False, True)]
            assert widths[0] <= widths[1]
            stats['orders'] += 1
    assert stats['orders'] == 243 and stats['minima'] == 486
    assert stats['shared winners'] and stats['tied tapes']
    assert stats['completable proper subgraphs']


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for check in (controls, hasse):
        counts = Counter()
        check(counts)
        print(check.__name__, dict(sorted(counts.items())))
