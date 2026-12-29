"""Check the numerical postorder writer independently of its correctness proof.

Compare a bounded right-first stack and component labels with a recursive
left-first walk and direct graph traversal. Check decoded bags separately.
Malformed jobs test the storage estimate outside the correctness domain.
"""

from collections import Counter
from itertools import combinations, product
from random import Random

from jump_width_completion_replay import accepts, complete, extract, measure


def size(state):
    todo, out = state

    def row(xs):
        return 1 + sum(x + 2 for x in xs)

    return (3 + sum(k + row(s) + row(b) + 4 for k, s, b in todo)
            + sum(int(leaf) + row(b) + 3 for leaf, b in out))


def least(xs):
    return max((x for x in xs if all(x <= y for y in xs)), default=0)


def tick(n, base, saved, state):
    todo, out = state
    if not todo:
        return state
    k, s, b = todo[0]
    ids = range(n)

    def edge(x, y):
        return (min(x, y), max(x, y)) in base

    def label(x):
        # Propagate the maximum vertex number over the original graph
        # with the boundary deleted. Every vertex has a self-loop.
        values = list(ids)
        for _ in ids:
            values = [max(values[j] for j in ids if i == j or
                          (i not in b and j not in b and edge(i, j))) for i in ids]
        return values[x] if x < n else 0

    def clique(c):
        return all(i == j or edge(i, j) or (i, j) in saved or (j, i) in saved
                   for i in c for j in c)

    def extend(z):
        return tuple(i for i in ids if i == z or i in e)

    def difference(u, v):
        return tuple(i for i in ids if i in u and i not in v)

    tag = label(least(s))
    d = tuple(i for i in ids if i not in b and label(i) == tag)
    e = tuple(i for i in ids if i in b and any(edge(x, i) for x in d))
    v = tuple(i for i in ids if i in d and clique(extend(i)))
    a = tuple(i for i in ids if i in b)
    if 0 < k <= n + 1 and s and v:
        z = least(v)
        right = (k-1, difference(s, d), a)
        left = (k-1, difference(d, (z,)), extend(z))
        return [right, left] + todo[1:], [(False, a)] + out
    return todo[1:], [(True, a)] + out


def checked(n, base, saved, state):
    after = tick(n, base, saved, state)
    assert size(after) <= size(state) + 2*n + 5*(n*n + n + 1) + 20
    return after


def check(n, base, totals):
    missing = [p for p in combinations(range(n), 2) if p not in base]
    width, filled, _ = complete(frozenset(range(n)), base, missing, accepts)
    # Also exercise the stack at widths zero and one. The production
    # branch there uses the fixed-cutoff routine and has no saved pairs.
    if width <= 1:
        filled = base
        totals['small'] += 1
    saved = sorted(filled - base, reverse=True)
    state = ([(n+1, tuple(range(n)), ())], [])
    for i in range(2*n+1):
        assert state[0] and len(state[1]) == i
        state = checked(n, base, saved, state)
        totals['transitions'] += 1
    todo, tape = state
    assert not todo and checked(n, base, saved, state) == state
    assert tape == extract(range(n), base, filled)
    assert measure(n, base, tape) == width
    totals['tapes'] += 1


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    totals = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for bits in product((False, True), repeat=len(pairs)):
            check(n, frozenset(p for p, b in zip(pairs, bits) if b), totals)
    assert totals['tapes'] == 1100
    print('all simple graphs through five vertices', dict(totals))
    rng = Random(8319601)
    totals = Counter()
    for n in range(6, 10):
        for threshold in range(1, 10):
            base = frozenset(p for p in combinations(range(n), 2) if rng.randrange(10) < threshold)
            check(n, base, totals)
    print('seeded graphs from six to nine vertices', dict(totals))

    totals = Counter()
    for n in range(7):
        def row():
            return tuple(rng.randrange(n+4) for _ in range(rng.randrange(2*n+5)))

        for _ in range(200):
            base = frozenset(p for p in combinations(range(n), 2) if rng.getrandbits(1))
            saved = [(rng.randrange(n+3), rng.randrange(n+3)) for _ in range(n+2)]
            todo = [(rng.choice((0, 1, n+1, n+2, 5000)), row(), row()) for _ in range(3)]
            out = [(False, row())]
            new, tape = checked(n, base, saved, (todo, out))
            assert tape[1:] == out and new[-2:] == todo[1:]
            assert tape[0][1] == tuple(sorted(set(todo[0][2]) & set(range(n))))
            totals['tips' if tape[0][0] else 'forks'] += 1
    assert totals['forks'] and totals['tips']
    print('arbitrary jobs with duplicate and out-of-range entries', dict(totals))


if __name__ == '__main__':
    main()
