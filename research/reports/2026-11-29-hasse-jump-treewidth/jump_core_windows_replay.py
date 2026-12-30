"""Independent checks of uncertain prefixes, support coverage and labelled tails.

Run with python3 -B. For longer tapes, use a small sublist of the allowed
windows and check the actual tape. Never allocate the full unary allowance.
"""

from collections import Counter
from itertools import permutations, product
from random import Random

from jump_exterior_span_replay import intervals, optimum, reading
from jump_local_supports_replay import guard, supports
from jump_two_replay import covers, read, rename


def rows(xs, budget):
    """Mirror the repeated division, binary masks and ordered prefix pairs."""
    result = []
    for i, h in product(range(len(xs)+1), repeat=2):
        left = budget
        for _ in range(h):
            left //= 2
        assert (left >= 1) == (2**h <= budget)
        win = xs[i:i+h] if left else ()
        masks = [()]
        for x in win:
            masks += [w+(x,) for w in masks]
        assert len(masks) <= max(1, budget)
        result.extend(frozenset(xs[:i]+w) for w in masks)
    unique = set(result)
    return unique, {v-u for u, v in product(unique, repeat=2)}


def ambiguity(xs, s):
    """Minimum window containing the uncertain part of prefix set s."""
    fixed = next((i for i, x in enumerate(xs) if x not in s), len(xs))
    end = max((i+1 for i, x in enumerate(xs) if x in s), default=0)
    return max(0, end-fixed)


def shifts(xs, ys):
    assert sorted(xs) == sorted(ys) == list(range(len(xs)))
    diffs = [ys.index(x)-i for i, x in enumerate(xs)]
    return max(diffs, default=0), -min(diffs, default=0)


def exhaustive():
    counts = Counter()
    for n in range(8):
        xs = tuple(range(n))
        banks = {}
        all_sets = {frozenset(x for x, keep in zip(xs, word) if keep)
                    for word in product((0, 1), repeat=n)}
        for h in range(n+1):
            for b in (2**h, 2**(h+1)-1):
                choices, guide = rows(xs, b)
                assert choices == {s for s in all_sets if 2**ambiguity(xs, s) <= b}
                assert intervals(xs) <= guide <= all_sets
                if h in banks:
                    assert banks[h] == (choices, guide)
                banks[h] = choices, guide
                counts['budgets'] += 1
        assert banks[n][1] == all_sets
        for ys in permutations(xs):
            a, c = shifts(xs, ys)
            cuts = {frozenset(ys[:i]) for i in range(n+1)}
            r = max(ambiguity(xs, s) for s in cuts)
            assert r <= min(n, a+c)
            assert cuts <= banks[r][0]
            assert intervals(ys) <= banks[r][1]
            if r:
                assert not cuts <= banks[r-1][0]
            counts['permutations'] += 1
            counts['strict improvement over displacement'] += r < min(n, a+c)
    assert counts['permutations'] == 5914
    assert counts['strict improvement over displacement']
    return counts


def extend(n, relation):
    names = list(range(n))
    for a in range(n):
        names.sort(key=lambda x: (x, a) not in relation)
    assert all(names.index(x) < names.index(y) for x, y in relation)
    return tuple(names)


def above():
    stats = Counter()
    rng = Random(85)
    for n in (5, 6, 7, 17, 21, 64):
        template = {(x, y) for x in range(n) for y in range(x+1, n) if x != 1 or y >= 4}
        edges = covers(n, template)
        assert edges == {(0, 1), (0, 2), (1, 4)} | {(x, x+1) for x in range(2, n-1)}
        tape = [(1, 2, 0), (1, 0, 1), (2, 0, 0), (4, 2, 0),
                (1, 1, 2), (1, 0, 3), (2, 0, 0), (4, 1, 0), (2, 0, 0),
                (4, 2, 1), (3, 1, 2), (1, 1, 4), (2, 0, 0), (4, 0, 1), (3, 2, 0)]
        for x in range(5, n):
            tape += [(1, 2, x), (2, 0, 0), (4, 1, 2), (3, 1, 0), (3, 2, 1)]
        cases = permutations(range(n)) if n <= 7 else (
            tuple(rng.sample(range(n), n)) for _ in range(24))
        for ys in cases:
            rel = rename(template, ys)
            xs = extend(n, rel)
            a, c = shifts(xs, ys)
            assert max(a, c) <= 2
            assert all(ambiguity(xs, frozenset(ys[:i])) <= a+c for i in range(n+1))
            moved = [(op, i, ys[j] if op == 1 else j) for op, i, j in tape]
            assert tuple(j for op, _, j in moved if op == 1) == ys
            assert set(supports(moved)) <= intervals(ys)
            for d in (False, True):
                read(moved, n, 3, d, reading(rename(edges, ys), d))
                stats['readings'] += 1
            stats['numberings'] += 1
            stats['extension changed the leaf order'] += xs != ys
    assert stats['numberings'] == 5952 and stats['extension changed the leaf order']
    return stats


def boundary_repairs():
    # Different orientation from above(). The two central leaves swap.
    base = {(0, 1), (1, 3), (0, 2), (4, 2), (4, 3)}
    for d in (False, True):
        graph = reading(base, d)
        assert optimum(5, graph, intervals(range(5))) == 4
        assert optimum(5, graph, rows(tuple(range(5)), 32)[1]) == 3
    for n, degree in ((17, 0), (21, 1)):
        xs = tuple(range(n))
        edges = base | {(x, x+1) for x in range(4, n-1)}
        tape = [(1, 2, 0), (1, 1, 2), (2, 0, 0), (4, 2, 1),
                (1, 0, 1), (1, 1, 3), (2, 0, 0), (4, 0, 1), (2, 0, 0),
                (4, 2, 0), (3, 2, 0), (1, 2, 4), (2, 0, 0), (4, 2, 1),
                (3, 1, 0), (3, 2, 1)]
        for x in range(5, n):
            tape.extend([(1, 2, x), (2, 0, 0), (4, 1, 2), (3, 1, 0), (3, 2, 1)])
        ys = tuple(j for op, _, j in tape if op == 1)
        assert shifts(xs, ys) == (1, 1)
        assert not guard(n, n, 4, degree)
        assert 4 <= 2**(4*4)*(n+1)**degree
        _, guide = rows(xs, 4)
        assert intervals(ys) <= guide
        assert set(supports(tape)) <= guide
        assert not set(supports(tape)) <= intervals(xs)
        for d in (False, True):
            read(tape, n, 3, d, reading(edges, d))
        print('guard miss repaired in both readings', n, degree, len(guide), 'distinct masks at b=4')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    print('prefixes', dict(exhaustive()))
    print('pentagons with chain above', dict(above()))
    boundary_repairs()
