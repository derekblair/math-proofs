"""Finite replay of Probe.Table and Probe.Elim, independent of Lean.

Keep every ticket's replacement list. Run all n inner ticks and all n
outer rounds, even after stabilization. Rows are packed low bit first.
The reference enumerates all XOR sums without performing elimination.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random


def contains(n, rows, target):
    mask = (1 << n) - 1
    rows = [r & mask for r in rows]
    target &= mask
    for i in range(n):
        bit = 1 << i
        pivot = next((r for r in rows if r & bit), 0)
        rows = [r ^ pivot if r & bit else r for r in rows]
        if target & bit:
            target ^= pivot
    assert not any(rows)
    return target == 0


def sums(rows):
    span = {0}
    for r in rows:
        span |= {v ^ r for v in span}
    return span


def tags(xs):
    return tuple(product(xs, (False, True)))


def drop(bank, tag):
    return tuple(u for u in bank if u != tag)


def value(rows, terminals, required, stats, *, raw=False, oracle=None):
    n = len(rows)
    directory = tags(range(n))
    free = tags(i for i in range(n) if i not in terminals)
    if not raw:
        assert sorted(set(terminals)) == terminals and set(terminals) <= set(range(n))
        assert sorted(set(required)) == required and set(required) <= set(terminals)

    def vector(t):
        i, adjacent = t
        if i >= n:
            return 0
        return rows[i] if adjacent else 1 << i

    @lru_cache(maxsize=4096)
    def test(b, t):
        if oracle is not None:
            return oracle(b, t)
        return contains(n, map(vector, b), vector(t))

    def clip(b):
        return tuple(t for t in directory if t in b)

    bank = ()
    for tag in reversed(tags(required)):
        if not test(bank, tag):
            bank = (tag,) + bank
    initial = bank

    def check_bank(b):
        assert len(b) <= max(2 * n, 2 * len(required))
        assert b == initial or b == clip(b)
        if raw:
            return
        assert set(initial) <= set(b) <= set(initial) | set(free)
        owners = [t[0] for t in b if t not in initial]
        assert len(set(owners)) == len(owners)
        if n <= 9:
            assert len(sums(map(vector, b))) == 1 << len(b)

    def options(s, x):
        old = [c for t, c in s if t[0] == x]
        # Delete the representative from the original bank for the test,
        # and from the ticket's replacement bank for the actual swap.
        swaps = [(t,) + drop(c, u) for (t, c), u in product(s, bank)
                 if u[0] == x and not test(drop(bank, u), t)]
        return old + swaps

    check_bank(initial)
    for _ in range(n):
        tickets = [(t, bank) for t in free if all(u[0] != t[0] for u in bank)]
        frozen = None
        for depth in range(n + 1):
            assert len(tickets) <= 2 * n
            stats['tables'] += 1
            hits = [(t, c) for t, c in tickets if not test(bank, t)]
            if frozen is not None:
                assert hits and tickets == frozen
                stats['frozen ticks'] += 1
            elif hits:
                frozen = tickets
                stats['longest exchange'] = max(stats['longest exchange'], depth)
            if depth == n:
                break
            if not hits:
                grown = []
                for t in free:
                    choices = options(tickets, t[0])
                    if choices:
                        c = clip(choices[0])
                        check_bank(c)
                        if not raw:
                            assert len(c) == len(bank) and all(u[0] != t[0] for u in c)
                        grown.append((t, c))
                tickets = grown
        if hits:
            t, c = hits[0]
            new = clip((t,) + c)
            if not raw:
                assert len(new) == len(bank) + 1
            bank = new
            stats['gains'] += 1
        check_bank(bank)
    stats['inputs'] += 1
    return max(0, len(bank) - (max(0, n - len(terminals)) + len(required)))


def graph(n, edges):
    rows = [0] * n
    for u, v in edges:
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return rows


def compare(rows, cases, stats):
    n = len(rows)
    rank = {}
    for side in range(1 << n):
        span = sums(rows[i] & ~side for i in range(n) if side >> i & 1)
        rank[side] = len(span).bit_length() - 1
    for state in cases:
        terminals = [i for i, k in enumerate(state) if k]
        required = [i for i, k in enumerate(state) if k == 1]
        fixed = sum(1 << i for i in terminals)
        left = sum(1 << i for i in required)
        expected = min(rank[s] for s in rank if s & fixed == left)
        actual = value(rows, terminals, required, stats)
        assert expected == actual, (rows, state, expected, actual)
    stats['graphs'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    trials = 0
    for n in range(4):
        for length in range(4):
            for rows in product(range(1 << n), repeat=length):
                space = sums(rows)
                for target in range(1 << n):
                    assert contains(n, rows, target) == (target in space)
                    trials += 1
    print('binary span tests through three columns and three generators', trials)

    stats = Counter()
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = (e for i, e in enumerate(pairs) if mask >> i & 1)
            compare(graph(n, edges), product(range(3), repeat=n), stats)
    print('all simple graphs and terminal splits through four vertices', dict(sorted(stats.items())))

    stats = Counter()
    rng = Random(19682)
    for n in range(5, 10):
        for _ in range(4):
            edges = (e for e in combinations(range(n), 2) if rng.getrandbits(1))
            cases = ([rng.randrange(3) for _ in range(n)] for _ in range(16))
            compare(graph(n, edges), cases, stats)
    print('seeded graphs through nine vertices', dict(sorted(stats.items())))

    stats = Counter()
    for n in (4, 8, 12, 16):
        # Number the interior backwards. The unit tags enter in increasing
        # order before the last free vertex forces a chain of exchanges.
        path = [0, *range(n - 2, 0, -1), n - 1]
        rows = graph(n, zip(path, path[1:]))
        assert value(rows, [0, n - 1], [0], stats) == 1
        assert stats['longest exchange'] == n - 3
    print('reverse-numbered paths', dict(sorted(stats.items())))

    stats = Counter()
    for n in (0, 1, 4, 7):
        rows = graph(n, zip(range(n), range(1, n)))
        for terminals, required in (([n + 1] * 12, [n, n + 1, n] * 5),
                                    ([0, 0], [2, 1, 2]), ([], [n + 10])):
            for oracle in (None, lambda b, t: False, lambda b, t: True,
                           lambda b, t: len(b) % 2 == t[1]):
                value(rows, terminals, required, stats, raw=True, oracle=oracle)
    print('storage checks with malformed lists and arbitrary predicates', dict(sorted(stats.items())))
