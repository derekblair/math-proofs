"""Finite checks for BagClockTape, BagClockRun and BagClockWidth.

Compare the two stacks with a tape indexed by signed integers. The width
tables below handle specified small domains only. This does not implement
or test the external exact treewidth algorithm.
"""

from collections import Counter
from functools import cache
from itertools import product

from jump_growth_replay import short_orders
from jump_width_incidence_replay import width


REJECT = (0, False, False)
DEFAULT = (REJECT, REJECT)


def step(program, config):
    state, left, right = config
    if state <= 1:
        return config
    row = program[state] if state < len(program) else DEFAULT
    new, bit, forward = row[right[0] if right else False]
    if forward:
        return new, (bit,) + left, right[1:]
    return new, left[1:], (left[0] if left else False, bit) + right[1:]


def size(config):
    # Two product nodes, the unary state and two zero-terminated lists.
    state, left, right = config
    return 5 + state + 2*(len(left) + len(right)) + sum(left) + sum(right)


def action_size(action):
    return 5 + sum(action)


def row_size(row):
    return 1 + sum(map(action_size, row))


@cache
def growth(program):
    return 1 + sum(1 + row_size(row) for row in program) + row_size(DEFAULT) + 6


def simulate(program, bits, ticks, stats):
    """Replay every tick, including the absorbing tail after either halt."""
    state, head = 2, 0
    ones = {i for i, bit in enumerate(bits) if bit}
    config = (2, (), bits)
    initial, increment = size(config), growth(program)
    for i in range(ticks):
        previous = config
        config = step(program, config)
        if state <= 1:
            assert config == previous
            continue

        # Literal reference tape. Its only stored data are nonblank cells.
        try:
            action = program[state][int(head in ones)]
        except IndexError:
            action = REJECT
            stats['missing rows'] += 1
        state, mark, forward = action
        if mark:
            ones.add(head)
        else:
            ones.discard(head)
        head += 1 if forward else -1
        stats['right' if forward else 'left'] += 1

        actual, left, right = config
        assert actual == state
        assert ones == ({head-j-1 for j, b in enumerate(left) if b}
                        | {head+j for j, b in enumerate(right) if b})
        assert size(config) <= size(previous) + action_size(action) + 6
        assert size(config) <= initial + (i+1)*increment
    assert size(config) <= initial + ticks*increment
    stats['runs'] += 1
    stats['ticks'] += ticks
    stats['accept' if state == 1 else 'reject' if state == 0 else 'live'] += 1
    return config


def small_tables():
    stats = Counter()
    # State 3 is missing. Halt rows deliberately contain active instructions.
    wake = ((2, True, True), (3, False, False))
    actions = tuple(product(range(4), (False, True), (False, True)))
    for row in product(actions, repeat=2):
        for length in range(5):
            for bits in product((False, True), repeat=length):
                simulate((wake, wake, row), bits, 9, stats)
    # All two-state, nonhalting binary transition tables, including turns
    # and overwrites on both sides of the input.
    active = tuple(a for a in actions if a[0] >= 2)
    for actions4 in product(active, repeat=4):
        program = (wake, wake, actions4[:2], actions4[2:])
        for bits in ((), (False,), (True,)):
            simulate(program, bits, 12, stats)
    assert simulate((), (), 0, stats) == (2, (), ())
    assert simulate((), (), 1, stats) == (0, (), (False, False))
    assert all(stats[key] for key in ('left', 'right', 'missing rows', 'live', 'accept', 'reject'))
    print('binary tables', dict(stats))


def bounded_width_table():
    """A fixed right-moving table for k=0, n<=6 and k=1,2, n<=4.

    For k=0 reject at the first edge. On at most four vertices a bipartite
    graph has width at most two and has a cycle iff it has four edges.
    """
    # Read the unary budget in states 2,3,4. A pair (r,t) then counts
    # remaining matrix cells and the number of further ones causing failure.
    rows = [DEFAULT, DEFAULT, None, None, None]

    def scan(zero, one):
        return (zero, False, True), (one, True, True)

    @cache
    def matrix(r, t):
        if not t:
            return 0
        if not r:
            return 1
        row = scan(matrix(r-1, t), matrix(r-1, t-1))
        rows.append(row)
        return len(rows)-1

    for k, limit in enumerate((6, 4, 4)):
        start = len(rows)
        rows[2+k] = scan(start, 3+k if k < 2 else 0)
        rows.extend([None]*(limit+1))
        for n in range(limit+1):
            first = matrix(n*n, (1, 4)[k]) if k < 2 else 1
            rows[start+n] = scan(first, start+n+1 if n < limit else 0)
    return tuple(rows)


def word(k, n, edges):
    def unary(i):
        return (True,)*i + (False,)

    return unary(k) + unary(n) + tuple((u, v) in edges for u in range(n) for v in range(n))


def ticks(quadratic, k, n, d):
    base = 2 if quadratic else k+2
    exponent = (k+1)**2 if quadratic else k+1
    scale = 1
    for _ in range(exponent):
        scale *= base
    return (scale * (n+1))**d


def orders():
    program = bounded_width_table()
    stats = Counter()
    cases = Counter()
    assert word(1, 2, {(1, 0)}) == (1, 0, 1, 1, 0, 0, 0, 1, 0)
    for quadratic in (False, True):
        for k in range(32):
            assert ticks(quadratic, k, 0, 1) <= ticks(quadratic, k+1, 0, 1)
    for n in range(7):
        for edges in short_orders(n):
            graph = [0]*n
            for i, j in edges:
                graph[i] |= 1 << j
                graph[j] |= 1 << i
            actual = width(tuple(graph))
            for k in range(3 if n <= 4 else 1):
                bits = word(k, n, edges)
                assert bits.index(False) == k and bits.index(False, k+1) == k+n+1
                assert len(bits) == k+n+2+n*n
                assert {divmod(i, n) for i, x in enumerate(bits[k+n+2:]) if x} == edges
                # For positive budgets on this small domain d=1 suffices.
                d = 1 if k else 2
                for quadratic in (False, True):
                    clock = ticks(quadratic, k, n, d)
                    factor = 2**((k+1)**2) if quadratic else (k+2)**(k+1)
                    assert clock == (factor*(n+1))**d and clock >= len(bits)
                    state, _, _ = simulate(program, bits, clock, stats)
                    assert state == int(actual <= k)
                cases[k, actual <= k] += 1
    assert cases[0, False] + cases[0, True] == 12589
    assert cases[1, False] and cases[1, True] and not cases[2, False]
    assert stats['ticks'] > stats['right'] and not stats['live']
    print('height at most two', len(program), 'rows', dict(cases))
    print('both clocks', dict(stats))


if __name__ == '__main__':
    small_tables()
    orders()
