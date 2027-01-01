"""Check cutoff search against elimination and the literal tape update.

Small instances enumerate every word, with all repeated keys. Larger
instances verify the component recurrence by following just reachable
keys. Neither test substitutes for execution of the Lean machine.
"""

from collections import Counter
from functools import cache
from itertools import product

from jump_bag_table_replay import accepts, automatic
from jump_blocks_replay import compatible, literal
from jump_decomposition_replay import cases, exact_width
from jump_solution_replay import reference, report_bit, width


def words(n, k):
    yield ()
    if k > 0:
        for i in range(n):
            for rest in words(n, k - 1):
                yield (i,) + rest


def compare(n, edges, stats):
    graph = set(edges) | {(y, x) for x, y in edges}
    vertices = tuple(range(n))
    neighbors = [set(y for y in vertices if (x, y) in graph) for x in vertices]
    optimum = exact_width(n, graph)
    guess, initial = automatic(n, edges)
    stats['orders'] += 1

    @cache
    def labels(b):
        rows = []
        for x in vertices:
            group = {x}
            if x not in b:
                while True:
                    more = set().union(*(neighbors[y] for y in group)) - set(b)
                    if more <= group:
                        break
                    group |= more
            rows.append(max(group))
        return tuple(rows)

    def key(b, h, i, j):
        return (tuple(x for x in vertices if x not in b and x not in h
                      and (i == n or labels(h)[x] == i) and j <= labels(b)[x]), b)

    @cache
    def split(k, b, h, i, j):
        """Test the two-boundary invariant for every recursive child."""
        s, _ = key(b, h, i, j)
        assert len(b) <= k+1 and len(h) <= k+1
        assert all(neighbors[x] <= set(s+b) for x in s)
        if not s:
            return ((True, b),)
        t = min(labels(b)[x] for x in s)
        d = {x for x in vertices if x not in b and labels(b)[x] == t}
        assert d <= set(s)
        assert set(key(b, h, i, t+1)[0]) == set(s)-d
        right = split(k, b, h, i, t+1)
        if not right:
            return ()
        rest = set().union(*(neighbors[x] for x in d)) - d
        assert rest <= set(b)
        if len(rest) > k:
            return ()
        for z in sorted(d):
            c = tuple(sorted(rest | {z}))
            assert set(key(c, b, t, 0)[0]) == d-{z}
            stats['left child keys'] += 1
            stats['boundary drops'] += bool(set(b)-set(c))
            left = split(k, c, b, t, 0)
            if left:
                tape = left + right + ((False, b),)
                assert accepts(n, edges, k, (s, b), tape)
                return tape
        return ()

    def bank_search(K):
        bs = tuple(words(n, K+1))
        assert len(bs) == sum(n**i for i in range(K+2)) <= (n+1)**(K+1)
        bank = [key(*args) for args in product(bs, bs, range(n+1), range(n+1))]
        assert len(bank) == len(bs)**2*(n+1)**2
        stats['word keys'] += len(bank)
        distinct = list(dict.fromkeys(bank))
        choices = [compatible(distinct, q) for q in distinct]
        stats['duplicate keys'] += len(bank)-len(distinct)
        index = {q: i for i, q in enumerate(distinct)}

        def pick(k, old, q, pairs):
            if len(set(q[1])) != len(q[1]) or len(q[1]) > k+1:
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

        for k in range(K+1):
            state, full = [()] * len(distinct), []
            for _ in range(n+1):
                state = [pick(k, state, q, pairs) for q, pairs in zip(distinct, choices)]
                if len(bank) <= 90:
                    after = [state[index[q]] for q in bank]
                    assert after == list(literal(n, edges, k, bank, full))
                    full = after
                    stats['literal comparisons'] += 1
            tape = state[index[(vertices, ())]]
            assert bool(tape) == (optimum <= k)
            if tape:
                assert reference(n, edges, tape) == width(tape) <= k
            stats['bank probes'] += 1

    if n <= 3:
        for K in range(3):
            bank_search(K)
    elif n == 4 and optimum > 1:
        bank_search(1)

    upper = 5*(guess+1)
    assert optimum <= upper
    answers = [split(k, (), (), n, 0) for k in range(upper+1)]
    for K in range(upper+1):
        least = sum(not tape for tape in answers[:K+1])
        assert least == min(K+1, optimum)
        assert bool(answers[K]) == (optimum <= K)
        if least <= K:
            result = answers[least]
            assert width(result) == optimum and len(result) == 2*n+1
            stats['strict improvements over initial'] += width(initial) > optimum
        else:
            result = initial
            stats['fallback'] += 1
        assert report_bit(n, edges, guess, width(result), result)
        stats['cutoffs'] += 1
    index = upper + 2
    allowance = (index+4)**(2*index+4)
    for K, degree in product((0, 1, 2), repeat=2):
        cap = upper if n+1 <= (index+4)**degree else K
        assert (n+1)**(cap+1) <= allowance**degree + (n+1)**(K+1)
        assert optimum <= cap or (optimum > K and n+1 > (optimum+6)**degree)
        if optimum <= cap:
            assert width(answers[optimum]) == optimum
            stats['adaptive successes'] += 1
        else:
            stats['adaptive fallbacks'] += 1
        stats['adaptive tests'] += 1
    labels.cache_clear()
    split.cache_clear()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    totals = Counter()
    for n, edges in cases():
        if n > 5:
            break
        compare(n, edges, totals)
    for n in (6, 8, 10):
        compare(n, tuple((i, i+1) for i in range(n-1)), totals)
        compare(n, tuple((n-1, i) for i in range(n-1)), totals)
        compare(n, tuple(product(range(n//2), range(n//2, n))), totals)
    print('two-boundary search', dict(sorted(totals.items())))
