"""Replay the component alphabets, their width search and the power test.

Generate all key occurrences. Equal keys see the same previous bank, so
the update works on their first occurrences and scatters back to compare
with a literal ordered product on tiny examples. Larger arithmetic tests
do not construct graphs, tables or tapes.
"""

from collections import Counter
from functools import cache
from itertools import product

from jump_bag_table_replay import accepts, automatic
from jump_blocks_replay import compatible, literal, partition
from jump_decomposition_replay import cases, exact_width
from jump_slices_replay import words
from jump_solution_replay import reference, report_bit, width


def shrink(b, a, e):
    m = b
    for _ in range(e):
        m //= a
        assert 0 <= m <= b
    assert m == b // a**e
    return m


def test(n, m, w, t, d, stats):
    assert t <= w <= 5*(t+1) and m <= n
    exp = 5*(t+1)+1
    q = (exp+5)**(2*(exp+1)+4)
    b = (w+2)**(w+1)
    assert b <= q <= b**73
    size = (m+1)**exp
    need = (m+1)**(w+1)
    assert need <= size <= need**6
    budget = (q+n+1)**d
    ok = shrink(budget, m+1, exp) > 0
    assert ok == (size <= budget)
    assert ((m if ok else 0)+1)**exp <= budget
    if m+1 <= (w+6)**d:
        assert ok
        stats['component checks'] += 1
        stats['component only'] += n+1 > (w+6)**d
    if need <= (b+n+1)**d:
        assert shrink((q+n+1)**(6*d), m+1, exp) > 0
        stats['region checks'] += 1
    if ok:
        assert need <= (b+n+1)**(73*d)
    stats['guard tests'] += 1
    stats['guard false'] += not ok
    return ok


def compare(n, edges, stats):
    graph = set(edges) | {(y, x) for x, y in edges}
    groups, _ = partition(n, edges)
    groups.append(())
    vertices = tuple(range(n))
    m = max(map(len, groups))
    optimum = exact_width(n, graph)
    guess, initial = automatic(n, edges)
    stats['orders'] += 1
    stats['disconnected'] += sum(bool(g) for g in groups) > 1

    @cache
    def labels(b):
        owner = list(vertices)
        for x, y in edges:
            if x not in b and y not in b:
                pair = (owner[x], owner[y])
                owner = [max(pair) if z in pair else z for z in owner]
        return owner

    def key(b, h, i, j):
        return (tuple(x for x in vertices if x not in b and x not in h
                      and (i == n or labels(h)[x] == i) and j <= labels(b)[x]), b)

    def step(k, old, q, pairs):
        if len(q[1]) > k+1 or len(set(q[1])) < len(q[1]):
            return ()
        tip = ((True, q[1]),)
        if accepts(n, edges, k, q, tip):
            return tip
        for i, j in pairs:
            if old[i] and old[j]:
                tape = old[i] + old[j] + ((False, q[1]),)
                if accepts(n, edges, k, q, tape):
                    return tape
        return ()

    cutoff = max(optimum, 1)
    bank = []
    for group in groups:
        bs = [tuple(group[i] for i in indices) for indices in words(len(group), cutoff+1)]
        assert all(set(b) <= set(group) for b in bs)
        assert len(bs) == sum(len(group)**i for i in range(cutoff+2))
        bank.extend(key(*args) for args in product(bs, bs, range(n+1), range(n+1)))
    assert len(bank) == (n+1)**2 * sum(
        sum(len(g)**i for i in range(cutoff+2))**2 for g in groups)
    assert (m+1)**(optimum+1) <= len(bank) + (optimum+2)**(optimum+1)
    assert len(bank) <= (n+1)**3 * (m+1)**(2*(cutoff+1))
    stats['smaller than global'] += len(bank) < (n+1)**2 * sum(
        n**i for i in range(cutoff+2))**2
    stats['keys'] += len(bank)
    distinct = list(dict.fromkeys(bank))
    stats['repeats'] += len(bank)-len(distinct)
    index = {q: i for i, q in enumerate(distinct)}
    choices = [compatible(distinct, q) for q in distinct]
    results = []
    for k in range(cutoff+1):
        state, full = [()] * len(distinct), []
        for _ in range(n+1):
            old = state
            state = [step(k, old, q, pairs) for q, pairs in zip(distinct, choices)]
            if len(distinct) <= 16:
                assert state == list(literal(n, edges, k, distinct, old))
                stats['distinct literal rounds'] += 1
            if len(bank) <= 125:
                after = [state[index[q]] for q in bank]
                assert after == list(literal(n, edges, k, bank, full))
                full = after
                stats['literal rounds'] += 1
            stats['rounds'] += 1
        # Scan in order and test the entire tape independently of its key.
        tape = next((w for w in state if len(w) == 2*n+1 and
                     reference(n, edges, w) == width(w) <= k), ())
        assert bool(tape) == (optimum <= k) == bool(state[index[(vertices, ())]])
        results.append(tape)
        stats['width probes'] += 1
    assert results.count(()) == optimum == width(results[optimum])
    assert report_bit(n, edges, guess, optimum, results[optimum])
    for degree in range(3):
        enabled = test(n, m, optimum, guess, degree, stats)
        answer = results[optimum] if enabled else initial
        assert optimum <= width(answer) <= width(initial)
        assert report_bit(n, edges, guess, width(answer), answer)
    labels.cache_clear()


def controls(stats):
    for w in (0, 1, 2, 4, 5, 9, 14, 31):
        for t in sorted({max(0, (w-1)//5), w}):
            e = 5*(t+1)+1
            for m in (2*w+1, (w+2)**4, 1 << (w+10)):
                boundary = (m+1)**e
                for x in (boundary-1, boundary, boundary+1):
                    assert bool(shrink(x, m+1, e)) == (x >= boundary)
                    stats['threshold checks'] += 1
                for d in (0, 1, 2, 6):
                    small = test(m, m, w, t, d, stats)
                    large = test(boundary, m, w, t, d, stats)
                    stats['vertex factor helps'] += large and not small


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    totals = Counter()
    for n, edges in cases():
        if n > 5:
            break
        if n <= 4 or max(map(len, partition(n, edges)[0])) <= 3:
            compare(n, edges, totals)
    for n, edges in [(6, ((3, 1), (5, 0), (4, 0))),
                     (7, ((6, 1), (6, 3), (4, 1), (4, 3), (5, 0))),
                     (8, ((4, 0), (0, 6), (5, 1), (5, 7), (7, 3)))]:
        compare(n, edges, totals)
    controls(totals)
    print('component alphabets', dict(sorted(totals.items())))
