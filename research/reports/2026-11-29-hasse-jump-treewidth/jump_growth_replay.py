"""Replay the consecutive-width promise using the actual incidence questions.

The cursor retains the preceding score when its next step is over budget.
Charge the repeated question on each remaining tick. Caches avoid duplicate
eliminations during the test only. All reported sizes count the nodes and
unary leaf weights of the tree code, without a source or a prefix witness.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

from jump_profiles_replay import covers, orders, rename
from jump_width_completion_replay import accepts, extract, measure
from jump_width_incidence_replay import direct, incidence, width
from jump_width_machine_replay import local


def order_size(n, ones):
    # (n, list of n Boolean rows). Each list contributes its terminal zero.
    return 2*n*n + 3*n + ones + 3


def symmetric(edges):
    return edges | {(y, x) for x, y in edges}


def without_leaves(rows):
    # For the second lift, omit degree-one vertices in a single batch.
    # Each removed edge costs width one when its missing end is restored.
    keep = [i for i, row in enumerate(rows) if row.bit_count() > 1]
    core = tuple(sum(1 << j for j, y in enumerate(keep) if rows[x] >> y & 1)
                 for x in keep)
    return max(int(any(rows)), width(core))


@cache
def lift(n, edges):
    """Eliminate the numbered lift, independently of the source width."""
    rows = incidence(n, symmetric(edges))
    size = n+n*n
    assert len(rows) == size
    # In strict orientation only the first n rows have true entries.
    code = size + 2 + 1 + sum(2 + 2*size + (row.bit_count() if x < n else 0)
                              for x, row in enumerate(rows))
    assert code == order_size(size, n*n+2*len(edges))
    actual = without_leaves(rows)
    if n <= 8:
        assert actual == width(rows)
    return actual, code


@cache
def profile(n, edges):
    # Source check by exhaustive permutation minima on small instances,
    # independent elimination on larger sources including the first lift.
    if n <= 6:
        w = direct(n, edges)
    else:
        rows = [0]*n
        for u, v in edges:
            rows[u] |= 1 << v
            rows[v] |= 1 << u
        w = width(tuple(rows))
    actual, size = lift(n, edges)
    assert max(2, w) == max(2, actual)
    return w, actual, size


def scan(n, arcs, k, stats):
    assert {x for x, _ in arcs}.isdisjoint(y for _, y in arcs)
    base = frozenset((min(x, y), max(x, y)) for x, y in arcs)
    source = k+2 + order_size(n, len(arcs))
    totals, previous = [], frozenset()
    for r in range(n+1):
        prefix = frozenset((i, j) for i, j in base if j < r)
        assert previous <= prefix and all(j == r-1 for _, j in prefix-previous)
        totals.append(profile(n, prefix))
        previous = prefix
    scores = [max(2, w) for w, _, _ in totals]
    assert scores[0] == 2
    assert all(a <= b <= a+1 for a, b in zip(scores, scores[1:]))

    cursor, value = 0, 2
    paid = []
    for j in range(n):
        assert cursor <= j and value == scores[cursor] <= max(2, k)
        assert cursor == j or scores[cursor+1] > k
        # The accumulator ((k,P),r,i) and the fold input (0,acc,j).
        accumulator = source+cursor+value+4
        assert accumulator <= 3*source+6 and accumulator+j+4 <= 4*source+10
        stats['step code size'] += accumulator+j+4
        # This is the strict fold. The query receives only value and a
        # numbered height-two order. Count even a repeated terminal refusal.
        exposed = frozenset((x, y) for x, y in base if x <= cursor and y <= cursor)
        actual, code = lift(n, exposed)
        assert 2 <= value <= max(2, actual) <= value+1
        yes = actual <= value
        charge = value+2+code
        paid.append((value, exposed, yes, charge))
        assert charge == value+2+totals[cursor+1][2]
        assert charge <= max(2, k)+2+order_size(n+n*n, (n+n*n)**2)
        stats['query code size'] += charge
        stats['matrix cells'] += (n+n*n)**2
        stats['negative replies'] += not yes
        stats['below floor'] += actual < value
        stats['calls'] += 1

        new = value + int(not yes)
        assert new == scores[cursor+1]
        if new <= k:
            cursor, value = cursor+1, new
        else:
            assert j == cursor or paid[-1] == paid[-2]
            stats['repeat ticks'] += int(j > cursor)
        assert source+cursor+value+4 <= 3*source+6

    expected = next((i for i in range(n) if scores[i+1] > k), n)
    assert len(paid) == n and cursor == expected and value == scores[cursor]
    assert sum(p[-1] for p in paid) == sum(
        scores[min(j, expected)]+2+totals[min(j, expected)+1][2] for j in range(n))
    if k >= 2:
        assert (cursor == n) == (totals[n][0] <= k)
        assert sum(not p[2] for p in paid) == value-2+n-cursor
        stats['width tests'] += 1
        stats['blocked scans'] += cursor < n
    else:
        assert cursor == 0 and all(p[2] for p in paid)
        stats['small budgets'] += 1
    return cursor == n


def short_orders(n):
    # Choose both levels and every subset of their product. Forget which
    # side each isolated point came from before counting labelled orders.
    seen = set()
    for lower in product((False, True), repeat=n):
        pairs = [(i, j) for i, j in product(range(n), repeat=2) if lower[i] > lower[j]]
        for bits in product((False, True), repeat=len(pairs)):
            edges = frozenset(e for e, live in zip(pairs, bits) if live)
            if edges not in seen:
                seen.add(edges)
                yield edges


def writer(n, base, stats):
    """Nest the new scan inside the strict value and completion folds."""
    low = local(n, base)
    expected = direct(n, base)
    assert low == min(2, expected)
    if low < 2:
        stats['local orders'] += 1
        return
    before = stats['calls']
    m = n+n*n

    def ask(k, edges):
        # A diagonal bit makes no difference at the incidence point (i,i).
        both = symmetric(edges)
        arcs = frozenset((x, n+i*n+j) for i, j in product(range(n), repeat=2)
                         for x in ([i, j] if (i, j) in both else [i]))
        yes = scan(m, arcs, k, stats)
        assert yes == accepts(frozenset(range(n)), edges, k)
        assert 2 <= k <= expected
        return yes

    w = 2
    for _ in range(n):
        w += int(not ask(w, base))
    assert w == expected
    filled = base
    jobs = [p for p in combinations(range(n), 2) if p not in base]
    for pair in jobs:
        if ask(w, filled | {pair}):
            filled |= {pair}
        else:
            stats['rejected fill'] += 1
    assert stats['calls']-before == (n+len(jobs))*m
    tape = extract(range(n), base, filled)
    assert measure(n, base, tape) == expected
    stats['tapes'] += 1
    stats['bag records'] += len(tape)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    small = Counter()
    for count in range(7):
        for order in short_orders(count):
            small['orders'] += 1
            for budget in range(count+2):
                scan(count, order, budget, small)
    assert small['orders'] == 12589 and small['blocked scans']
    print('labelled height at most two through six vertices', dict(sorted(small.items())))

    large = Counter()
    for a, b in ((3, 4), (4, 4), (4, 5)):
        total = a+b
        edges = frozenset(product(range(a), range(a, total)))
        for permutation in (range(total), range(total-1, -1, -1),
                            sorted(range(total), key=lambda x: x % a)):
            for budget in range(2, total+2):
                assert scan(total, rename(edges, permutation), budget, large) == (a <= budget)
    assert large['blocked scans'] and large['repeat ticks']
    print('complete bipartite orders', dict(sorted(large.items())))

    nested = Counter()
    for count in range(5):
        for order in {rename(r, p) for r in orders(count) for p in permutations(range(count))}:
            base = frozenset(tuple(sorted(e)) for e in covers(count, order))
            writer(count, base, nested)
    assert nested['local orders'] + nested['tapes'] == 243
    for a, b in ((2, 3), (3, 3), (3, 4)):
        writer(a+b, frozenset(product(range(a), range(a, a+b))), nested)
    assert nested['rejected fill'] and nested['repeat ticks']
    print('nested width recovery', dict(sorted(nested.items())))
