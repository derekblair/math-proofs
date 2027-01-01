"""Recover local first derivations from compiled rule tables.

Enumerate all alternatives at empty interfaces, where a cell is determined
by its bag and seen set. Also replay actual first-predecessor rows from
two-input scans. Compare the numbered stack to simultaneous iteration on
the original cells, including duplicate addresses and unsuccessful roots.
"""

from collections import Counter
from itertools import combinations, product

from jump_leaf_interior_replay import search
from jump_leaf_numbered_replay import compile_rules, size


def graph_rules(pool, edges):
    # Empty input and output interfaces, inactive inputs, price = capacity.
    # Each output is a terminal of load |bag|. Only graph and productivity
    # tests constrain the alternatives, in order of arity then pool order.
    rules = {}
    for v in dict.fromkeys(pool):
        bag, seen = v

        def allowed(x):
            child, below = x
            fresh = below & ~bag
            return (fresh and not (bag & below & ~child)
                    and not any(e & fresh and e & ~below for e in edges))

        live = [x for x in pool if allowed(x)]
        alts = [()] if seen == bag else []
        alts.extend((x,) for x in live if seen == bag | x[1])
        alts.extend((x, y) for x, y in product(live, repeat=2)
                    if not (x[1] & y[1] & ~bag) and seen == bag | x[1] | y[1])
        rules[v] = alts
    return rules


def reference(rules):
    """Read the first tree directly on cells, independent of addresses."""
    known = {}
    while True:
        fresh = {}
        for v, alts in rules.items():
            if v not in known:
                for xs in alts:
                    if all(x in known for x in xs):
                        fresh[v] = (v, tuple(known[x] for x in xs))
                        break
        if not fresh:
            return known
        known.update(fresh)


def journal(table, stats):
    log, keys = [], set()
    for _ in table:
        batch = []
        for i, alts in table:
            if i in keys:
                continue
            enabled = [xs for xs in alts if keys.issuperset(xs)]
            if enabled:
                batch.append((i, enabled[0]))
                stats['ties'] += len(enabled) > 1
        if not batch:
            break
        log.extend(batch)
        keys.update(i for i, _ in batch)
    return log


def drive(log, root, clock):
    todo, tape = [root], []
    growth = 2 * size(log) + 1
    for _ in range(clock):
        if not todo:
            break  # all further ticks leave the state fixed
        before = size((todo, tape))
        i = todo.pop(0)
        xs = next((xs for j, xs in log if j == i), [])
        todo[:0] = reversed(xs)
        tape.insert(0, (i, len(xs)))
        assert size((todo, tape)) <= before + growth
    return todo, tape


def decode(pool, tape):
    stack = []
    for i, arity in tape:
        assert i == pool.index(pool[i]) and 0 <= arity <= 2
        assert len(stack) >= arity
        split = len(stack) - arity
        stack[split:] = [(pool[i], tuple(stack[split:]))]
    assert len(stack) == 1
    return stack[0]


def trial(pool, rules, stats):
    table = [(i, list(map(list, alts))) for i, alts in compile_rules(pool, rules)]
    log = journal(table, stats)
    expected = reference(rules)
    assert {pool[i] for i, _ in log} == set(expected)
    stats['tables'] += 1
    stats['duplicates'] += len(pool) - len(rules)
    stats['unreachable'] += len(rules) - len(expected)
    lengths = {}
    for v, tree in expected.items():
        todo, tape = drive(log, pool.index(v), len(table))
        assert not todo and decode(pool, tape) == tree
        assert len(tape) == len({pool[i] for i, _ in tape}) <= len(set(pool))
        stats['witnesses'] += 1
        stats['positions'] += len(tape)
        stats['binary positions'] += sum(arity == 2 for _, arity in tape)
        lengths[v] = len(tape)
    return lengths


def main():
    stats = Counter()
    for n in range(4):
        edges = [x | y for x, y in combinations([1 << i for i in range(n)], 2)]
        for bits in range(1 << len(edges)):
            graph = [e for i, e in enumerate(edges) if bits >> i & 1]
            for cap in range(n + 1):
                pool = [(b, s) for b in range(1 << n) for s in range(1 << n)
                        if b.bit_count() <= cap and not (b & ~s)]
                for seq in (pool, pool[::-1] + pool[::4]):
                    trial(seq, graph_rules(seq, graph), stats)
    assert all(stats[k] for k in ('duplicates', 'unreachable', 'ties', 'binary positions'))
    print('empty interfaces through three names', dict(sorted(stats.items())))

    stats.clear()
    visit = search(2, Counter())
    guide = (7, (9,), (18,))
    for cap in (1, 2, 3):
        for graph in ((), (9, 18), (3, 6, 9, 18), (3, 5, 6, 9, 18)):
            book = visit(guide, frozenset(graph), cap, 3)
            pool = [v for v, _ in book.steps]
            rules = {v: [tuple(pool[j] for j in pred)] for v, pred in book.steps}
            lengths = trial(pool[::-1], rules, stats)
            assert all(pool[i] in lengths for i in book.roots.values())
            stats['accepted roots'] += len(book.roots)
    assert stats['accepted roots'] and stats['binary positions']
    print('two-input first predecessors', dict(sorted(stats.items())))

    stats.clear()
    for n in range(2, 17):
        # No unary shortcut can add a name at an empty internal bag.
        pool = [(1 << i, 1 << i) for i in range(n)]
        pool += [(0, (1 << i) - 1) for i in range(2, n + 1)]
        lengths = trial(pool, graph_rules(pool, ()), stats)
        assert lengths[pool[-1]] == len(pool) == 2 * n - 1
    print('full pool used at the root', dict(sorted(stats.items())))

    # Arbitrary rules can repeat a nonempty child. Here the local
    # separation hypothesis fails, and two ticks leave one child pending.
    log = journal([(0, [[]]), (1, [[0, 0]])], Counter())
    assert drive(log, 1, 2)[0] == [0]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
