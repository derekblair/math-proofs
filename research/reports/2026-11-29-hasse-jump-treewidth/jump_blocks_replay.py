"""Finite checks of component keys, synchronous search and certificate size.

Keep the original names, unused labels, repeated keys and failed tapes.
Small examples also use the literal ordered product of all live cells.
These checks cover the recurrence, the branch tests and table sizes.
"""

from collections import Counter
from itertools import product

from jump_active_replay import gate
from jump_bag_signals_replay import check
from jump_bag_table_replay import accepts, automatic, keys, local_width
from jump_bank_mail_replay import measure
from jump_decomposition_replay import cases, exact_width
from jump_solution_replay import reference, report_bit, width


def partition(n, edges):
    vertices = range(n)
    step = [{i} for i in vertices]
    # Check the looped reachability scan against independent component unions.
    owner = list(vertices)
    for x, y in edges:
        step[x].add(y)
        step[y].add(x)
        a, b = owner[x], owner[y]
        owner = [max(a, b) if v in (a, b) else v for v in owner]
    floods = []
    for y in vertices:
        reached = {y}
        for _ in vertices:
            reached = {x for x in vertices if step[x] & reached}
        floods.append(reached)
    labels = [max(y for y in vertices if step[x] & floods[y]) for x in vertices]
    assert labels == owner
    members = [tuple(x for x in vertices if labels[x] == i) for i in vertices]
    suffix = [tuple(x for x in vertices if labels[x] >= i) for i in range(n+1)]
    for i, group in enumerate(members):
        assert set(suffix[i]) == set(group) | set(suffix[i+1])
        assert set(group).isdisjoint(suffix[i+1])
        assert not group or max(group) == i
    return members, suffix


def compatible(distinct, key):
    """Skip pairs ruled out by length, coverage or running intersection."""
    inside, root = map(set, key)
    region = inside | root
    children = [(i, len(a), set(a+b)) for i, (a, b) in enumerate(distinct)
                if set(a) <= inside and set(b) <= region]
    return [(i, j) for i, a, left in children for j, b, right in children
            if a+b+1 == len(inside) and left | right | root == region
            and left & right <= root]


def literal(n, edges, k, bank, before):
    live = [tape for tape in before if tape]
    for key in bank:
        tip = ((True, key[1]),)
        if accepts(n, edges, k, key, tip):
            yield tip
            continue
        for left, right in product(live, repeat=2):
            tape = left + right + ((False, key[1]),)
            if accepts(n, edges, k, key, tape):
                yield tape
                break
        else:
            yield ()


def compare(n, edges, stats, matching=False):
    members, suffix = partition(n, edges)
    largest = max(map(len, members), default=0)
    bank = [tuple(tuple(group[i] for i in side) for side in key)
            for group in members for key in keys(len(group))]
    local = set(bank)
    bank.extend((part, ()) for part in suffix)
    cells = len(bank)
    assert cells == sum(3**len(group) for group in members)+n+1
    assert 3**largest <= cells <= n*3**largest+n+1
    stats['orders'] += 1
    stats['disconnected'] += sum(bool(g) for g in members) > 1
    stats['unused labels'] += members.count(())
    if matching:
        pairs = n//2
        assert largest <= 2 and cells == 12*pairs+1 <= 20*pairs+1
        stats['matchings'] += 1
        stats['matching savings'] += cells < 3**n
    distinct = list(dict.fromkeys(bank))
    index = {key: i for i, key in enumerate(distinct)}
    stats['duplicate keys'] += cells-len(distinct)
    choices = [compatible(distinct, key) for key in distinct]
    expected = {key: local_width(edges, key) for key in local}
    for i, part in enumerate(suffix):
        optimum = max((expected[(g, ())] for g in members[i:] if g), default=0)
        assert expected.setdefault((part, ()), optimum) == optimum
    optimum = expected[(tuple(range(n)), ())]
    if n <= 8:
        graph = set(edges) | {(y, x) for x, y in edges}
        assert exact_width(n, graph) == optimum
        stats['whole graph eliminations'] += 1
    if matching:
        assert optimum == int(n > 0)

    def select(k, before, key, pairs):
        if len(key[1]) > k+1:
            return ()
        tip = ((True, key[1]),)
        if accepts(n, edges, k, key, tip):
            return tip
        if before:
            for i, j in pairs:
                if not before[i] or not before[j]:
                    continue
                tape = before[i] + before[j] + ((False, key[1]),)
                if accepts(n, edges, k, key, tape):
                    return tape
        return ()

    # Every local key and every suffix is tested, including multiple
    # occurrences at empty labels. A repeated key sees the same pool.
    passing = []
    for k in range(n+1):
        state, full = [], []
        for j in range(1, n+2):
            state = [select(k, state, key, pairs) for key, pairs in zip(distinct, choices)]
            after = [state[index[key]] for key in bank]
            if n <= 3 or cells <= 25:
                assert after == list(literal(n, edges, k, bank, full))
                stats['literal comparisons'] += 1
            full = after
            assert len(full) == cells
            for key, tape in zip(distinct, state):
                if tape:
                    assert expected[key] <= k
                if len(key[0]) < j:
                    assert bool(tape) == (expected[key] <= k)
            stats['rounds'] += 1
            stats['cells'] += cells
            stats['failed cells'] += full.count(())
        # Measure list, pair and leaf codes including every duplicate.
        encoded = [[(tag, list(row)) for tag, row in tape] for tape in full]
        size, depth = measure(encoded)
        tape_space = (2*n+1)*(n*n+n+4) + (2*n+1)+1
        assert cells <= depth <= size <= cells*tape_space+cells+1
        first = next((tape for tape in full if len(tape) == 2*n+1
                      and check(n, edges, tape) is not None and width(tape) <= k), ())
        assert bool(first) == (optimum <= k)
        if first:
            assert reference(n, edges, first) == width(first)
            assert check(n, edges, first[:-1]) is None
        passing.append(first)
        stats['width probes'] += 1
    least = sum(not tape for tape in passing[:n])
    assert least == optimum == width(passing[least])
    guess, original = automatic(n, edges)
    assert report_bit(n, edges, guess, least, passing[least])
    active = len({v for edge in edges for v in edge})
    for degree in (0, 1, 2):
        i = 5*(guess+1)+2
        budget = 9 * ((i+4)**(2*i+4)*(n+1))**degree
        quotient = budget
        for _ in range(largest):
            quotient //= 3
        enabled = quotient >= 1
        assert enabled == (3**largest <= budget)
        assert enabled or largest > 2
        assert 3**(largest if enabled else 0) <= budget
        old = passing[least] if gate(degree, guess, n, active) else original
        chosen = passing[least] if enabled else old
        assert optimum <= width(chosen) <= width(old)
        assert report_bit(n, edges, guess, width(chosen), chosen)
        stats['guard tests'] += 1
        stats['fallback'] += not enabled
        stats['new exact branch'] += enabled and not gate(degree, guess, n, active)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    totals = Counter()
    for n, edges in cases():
        if n > 5:
            break
        if n <= 4 or max(map(len, partition(n, edges)[0])) <= 4:
            compare(n, edges, totals)
    for n, edges in [(7, ((6, 1), (6, 3), (4, 1), (4, 3), (5, 0))),
                     (8, ((4, 0), (0, 6), (5, 1), (5, 7), (7, 3))),
                     (10, ()), (12, ((11, 1), (3, 1), (6, 4), (0, 5)))]:
        compare(n, edges, totals)
    for m in (*range(7), 8, 10):
        compare(2*m, tuple((i, 2*m-1-i) for i in range(m)), totals, matching=True)
    print('component tables', dict(sorted(totals.items())))
