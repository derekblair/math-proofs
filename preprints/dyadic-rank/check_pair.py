"""Check the pair formula, its finite register tape and joint signed output.

Run with python3 -B and assertions enabled. The reference enumerates
injections directly. No compiler step sees any weights or a modulus.
"""
from collections import Counter
from functools import cache
from itertools import chain, product
from random import Random

from check_archive import bank, c, search
from check_compact import more_cases, solve
from check_controller import field_words
from check_joint import cases, check_output, literal
from check_shift import ShiftBank, transport


@cache
def factor(p, d):
    if not p:
        return 1
    return d + 2 + factor(p-1, d) + (p-1)*(factor(p-1, 2*d+1)+1) + 5


def compile_host(graph, p):
    """Emit left accumulators, then the next term one register higher."""
    n, program = len(graph), []
    base = (p+2)*n

    def lit(s, x):
        assert x in (-1, 0, 1)
        program.append(('const', s, x, None))

    def binary(op, s):
        program.append((op, s, s, s+1))

    def leaf(s, i, x):
        lit(s, 1)
        program.append(('mul', s, s, i*n+x))

    def weight(s, tree, a):
        if isinstance(tree, int):
            leaf(s, tree, a)
        else:
            weight(s, tree[0], a)
            weight(s+1, tree[1], a)
            binary('mul', s)

    def inject(s, vertices, rows):
        if not rows:
            lit(s, 1)
            return
        first, tail = rows[0], rows[1:]
        lit(s, 0)
        for a in vertices:
            weight(s+1, first, a)
            binary('add', s)
        inject(s+1, vertices, tail)
        binary('mul', s)
        lit(s+1, 0)
        for i, row in enumerate(tail):
            merged = tail[:i] + [(first, row)] + tail[i+1:]
            inject(s+2, vertices, merged)
            binary('add', s+1)
        lit(s+2, -1)
        binary('mul', s+1)
        binary('add', s)

    lit(base, 0)
    volume, pairs = 0, 0
    for x, y in product(range(n), repeat=2):
        vertices = [a for a in range(n) if a != x and a != y
                    and a in graph[x] and y in graph[a]]
        if x == y or len(vertices) < p:
            continue
        pairs += 1
        volume += len(vertices)+1
        leaf(base+1, 0, x)
        leaf(base+2, 1, y)
        binary('mul', base+1)
        inject(base+2, vertices, list(range(2, p+2)))
        binary('mul', base+1)
        binary('add', base)
    assert volume <= n*n*(n+1)
    walks = sum(sum(a in row for row in graph)*len(set(graph[a])) for a in range(n))
    assert volume-pairs <= walks and (not p or volume <= 2*walks)
    assert len(program) <= 1 + volume*(factor(p, 2)+7)
    top = max(j for _, j, _, _ in program)
    assert top-base <= 3*p+2
    return program, dict(instructions=len(program), scratch=top-base+1,
                         volume=volume, pairs=pairs, walks=walks)


def sweep(program, rows, q, stats, *, ripple=False, bits=None):
    """Run the emitted instructions. Reverse using local frames only."""
    def reduce(x):
        return x if q is None else x % q

    n = len(rows[0])
    width = bits if bits is not None else (c(q) if q else 0)
    ell = c(1+max([1]+[abs(x) for row in rows for x in row]))
    if ripple:
        plus, times = field_words(width, q)
        inputs = [times(q-1 if x < 0 else 1, ell, abs(x)) for row in rows for x in row]
        assert inputs == [x % q for row in rows for x in row]

        def multiply(x, y):
            return times(x, width, y)
    else:
        inputs = [reduce(x) for row in rows for x in row]

        def plus(x, y):
            return reduce(x+y)

        def multiply(x, y):
            return reduce(x*y)
    base = len(inputs)
    # Uninitialized scratch detects any read before the first write.
    registers = inputs + [None]*(3*(len(rows)-2)+3)
    stack, payload, operations = [], 0, 0
    for op, j, a, b in program:
        assert base <= j < len(registers)
        if op == 'const':
            stack.append((op, j, None, None, None, None))
            registers[j] = reduce(a)
        elif op == 'add':
            stack.append((op, j, a, b, None, None))
            registers[j] = plus(registers[a], registers[b])
            operations += 1
        else:
            u, v = registers[a], registers[b]
            stack.append((op, j, a, b, u, v))
            payload += 2
            registers[j] = multiply(u, v)
            operations += 1
    assert registers[:base] == inputs
    assert len(stack) == len(program) and payload <= 2*len(stack)
    total = registers[base]
    adj = [0]*len(registers)
    del registers
    adj[base] = 1
    while stack:
        op, j, a, b, u, v = stack.pop()
        g, adj[j] = adj[j], 0
        if op == 'const':
            continue
        # j aliases a. Clear it before applying either contribution.
        adj[a] = plus(adj[a], g if op == 'add' else multiply(v, g))
        adj[b] = plus(adj[b], g if op == 'add' else multiply(u, g))
        operations += 2 if op == 'add' else 4
    assert operations <= 5*len(program)
    assert all(g == 0 for g in adj[base:])
    values = {divmod(i, n): multiply(x, adj[i]) for i, x in enumerate(inputs)}
    if q is not None:
        products = 3*(payload//2)
        add, mul = 2*(width+1), 4*(width+1)*width
        common = (operations-products)*add+products*mul
        assert common <= len(program)*3*(add+mul)
        stats.update(sweeps=1, multiplications_at_exit=base, operations=operations,
                     sweep_columns=common, point_columns=base*(4*(width+1)*ell+mul),
                     frames=len(program), saved=payload, binary=q == 2)
    return total, values


def check(graph, order, rows, stats):
    n, h = len(order), len(rows)
    assert sorted(order) == list(range(n)) and all(x not in graph[x] for x in order)
    assert all(len(row) == n for row in rows)
    program, counts = compile_host(graph, h-2)
    stats.update(counts)
    stats.update(cases=1, empty=not n, no_pair=not counts['pairs'])
    total, exact = literal(graph, order, rows)
    answer, values = sweep(program, rows, None, stats)
    assert total == answer and len(values) == n*h
    assert all(values[j] == exact[j] for j in values)
    stats.update(cancelling=not total and any(values.values()),
                 negative=sum(x < 0 for x in values.values()))
    M = max([1]+[abs(x) for row in rows for x in row])
    radius = (n*M)**h
    t = c(2*radius+1)
    b = c(search(t))
    k = b*t + 1
    qs = bank(t)[:t]
    assert len(qs) == t and all(q <= 2**b for q in qs)
    if not t:
        assert not values
        reg = ShiftBank(b, 0, 0)
        reg.load([], 0)
        assert reg.take(0) is None and sum(reg.bill.values()) == transport(b, 0, 0)
        restored = {}
    else:
        def read_at(q):
            z, table = sweep(program, rows, q, stats, bits=b)
            assert z == total % q and all(table[j] == exact[j] % q for j in table)
            return table.__getitem__

        restored = solve(b, k, qs, read_at, radius, list(values), exact, stats)
    assert restored == values
    for i in range(h):
        assert sum(restored[i, x] for x in order) == total
    stats.update(entries=n*h, row_sums=h, rounds=t)
    check_output(restored, radius, stats)


def exhaustive():
    """For every directed host, reuse the tape on two distinct weight tables."""
    order = (3, 0, 1, 2)
    edges = [(x, y) for x in order for y in order if x != y]
    tables = ([[1, -2, 1, 0], [1, 2, 1, 1], [0, 1, -1, 2], [0, -2, 2, -4]],
              [[2, 3, -1, -2], [-1, 3, 1, 2], [1, 0, 2, -3], [2, -3, -1, 1]])
    stats = Counter()
    for mask in range(1 << len(edges)):
        graph = [[] for _ in order]
        for j, (x, y) in enumerate(edges):
            if mask >> j & 1:
                graph[x].append(y)
        program, counts = compile_host(graph, 2)
        stats.update(hosts=1, used=bool(counts['pairs']))
        for rows in tables:
            total, exact = literal(graph, order, rows)
            for q in (None, 2, 3):
                z, table = sweep(program, rows, q, stats)
                assert z == (total % q if q else total)
                assert all(table[j] == (exact[j] % q if q else exact[j]) for j in table)
                stats.update(comparisons=len(table))
    assert stats['hosts'] == 4096 and stats['comparisons'] == 4096*2*3*16
    print('exhaustive directed hosts', stats)


def stress():
    """Add asymmetric graphs, repeated arcs, larger arities and signed magnitudes."""
    rng = Random(18256)
    for p in range(5):
        for copies in (1, 2):
            n = p+3
            graph = [[y for y in range(n) if x != y and rng.randrange(5)]*copies
                     for x in range(n)]
            rows = [[rng.randrange(-7, 8) for _ in range(n)] for _ in range(p+2)]
            yield graph, rng.sample(range(n), n), rows
    yield [[y for y in range(6) if x != y] for x in range(6)], range(6), [[1]*6]*6


def ripple_checks():
    stats = Counter()
    for graph, order, rows in chain(cases(), more_cases()):
        program, _ = compile_host(graph, len(rows)-2)
        total, exact = literal(graph, order, rows)
        for q in (2, 3, 7, 17):
            z, table = sweep(program, rows, q, stats, ripple=True)
            assert z == total % q and all(table[j] == exact[j] % q for j in table)
    assert stats['sweeps'] == 56 and stats['multiplications_at_exit'] == 656
    print('ripple words', stats)


def main():
    ripple_checks()
    for name, inputs in [('previous', chain(cases(), more_cases())), ('stress', stress())]:
        stats = Counter()
        for case in inputs:
            check(*case, stats)
        assert stats['sweeps'] == stats['rounds'] == stats['reciprocals']
        assert stats['multiplications_at_exit'] == stats['queries']
        assert stats['output_words'] == stats['entries']
        assert stats['binary'] == stats['streams']
        assert stats['operations'] <= 5*stats['frames']
        assert stats['negative'] and stats['saved']
        if name == 'previous':
            assert stats['entries'] == 164 and stats['cancelling'] and stats['empty']
        print(name, stats)
    exhaustive()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
