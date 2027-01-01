"""Check the numbered closure with an independent intersection of closed sets.

The first address of a duplicated state represents every copy. Missing
children get the address just beyond the end. Count constructors using
the unary natural, product and list codes from the cost model.
"""

from collections import Counter
from itertools import combinations, product


def compile_rules(pool, rules):
    first = {}
    for i, v in enumerate(pool):
        first.setdefault(v, i)
    return [(first[v], [tuple(first.get(w, len(pool)) for w in k) for k in rules[v]])
            for v in pool]


def size(x):
    if isinstance(x, int):
        return x + 1
    if isinstance(x, tuple):
        assert len(x) == 2
        return 1 + size(x[0]) + size(x[1])
    return 1 + sum(1 + size(y) for y in x)


def evaluate(table, rounds):
    prev = []
    for _ in range(rounds):
        prev = [v for v, ks in table if v in prev or any(
            all(w in prev for w in k) for k in ks)]
        assert size(prev) <= size(table)
    return prev


def oracle(pool, rules):
    # Intersect every model of the Horn implications, without iteration.
    states = sorted(set(pool))
    result = set(states)
    for bits in product((0, 1), repeat=len(states)):
        model = {v for v, b in zip(states, bits) if b}
        if all(v in model or not any(set(k) <= model for k in rules[v]) for v in states):
            result &= model
    return result


def trial(pool, rules, stats):
    m = len(pool)
    raw = compile_rules(pool, rules)
    table = [(v, list(map(list, ks))) for v, ks in raw]
    choices = 1 + m + m*m
    assert all(len(ks) <= choices for _, ks in table)
    line_limit = m + 1 + (choices * (2*m+6) + 1) + 1
    assert size(table) <= m * (line_limit + 1) + 1
    result = evaluate(table, len(set(pool)))
    expected = oracle(pool, rules)
    assert {pool[i] for i in result} == expected
    assert result == [pool.index(v) for v in pool if v in expected]
    assert result == evaluate(table, len(set(pool)) + 1)
    stats['tables'] += 1
    stats['states reached'] += len(expected)
    stats['empty closures'] += not expected
    stats['duplicates'] += len(set(pool)) < m
    if expected and evaluate(table, len(set(pool))-1) != result:
        stats['last round necessary'] += 1


def main():
    stats = Counter()
    for n in range(3):
        pool = tuple(range(n))
        options = [k for j in range(3) for k in product(pool, repeat=j)]
        choices = [s for i in range(len(options)+1) for s in combinations(options, i)]
        for rows in product(choices, repeat=n):
            trial(pool, dict(zip(pool, rows)), stats)
    print('all ordered alternatives through two states', dict(sorted(stats.items())))
    stats = Counter()
    # Distinct states in nonnumerical order. Every possible single rule,
    # including missing children and rules that recursively cite themselves.
    for pool in [(8, 3, 5), (8, 3, 8, 5)]:
        choices = [()] + [(k,) for j in range(3) for k in product((8, 3, 5, 99), repeat=j)]
        for rows in product(choices, repeat=3):
            trial(pool, dict(zip((8, 3, 5), rows)), stats)
    assert stats['last round necessary'] and stats['duplicates']
    print('single rules with a missing address', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
