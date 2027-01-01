"""Finite comparisons for Sections 121–124. Run with python3 -B.

Compare literal assignments with a guarded joint solve on representative
pins. Check every row comparison, CRT port, digit, cut and signed output.
The bill covers the schedule components described in the paper.
"""
from collections import Counter
from itertools import product
from math import prod

from check_archive import c
from check_controller import digit, field_words, finish, wide
from check_direct import adc, before
from check_joint import cases, check_output, literal, opening_reader
from check_shift import ShiftBank
from check_tiled import coefficients


def more_cases():
    def complete(n):
        return [[j for j in range(n) if j != i] for i in range(n)]

    # Signed multiples with a shared zero and a repeated neighbor.
    yield ([[1, 1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]], (3, 0, 1, 2),
           [[1, -2, 1, 0], [1, 2, 1, 1], [0, 1, -1, 2], [0, -2, 2, -4]])
    # Neither row is an integer multiple of the other.
    yield (complete(4), (2, 3, 1, 0),
           [[1]*4, [1]*4, [2, -2, 2, 2], [3, -3, 3, 3]])
    yield complete(5), (1, 3, 4, 0, 2), [[1]*5 for _ in range(5)]
    yield complete(4), (0, 1, 2, 3), [[1]*4, [1]*4, [0]*4, [2]*4]
    yield complete(3), (2, 1, 0), [[1]*3 for _ in range(4)]


def signed_product(ell, x, y):
    w = 2*ell
    z = wide(w, abs(x), ell, abs(y))
    zero = adc(w, z, (1 << w)-1) < 1 << w
    value = 0 if zero else (-z if (x < 0) != (y < 0) else z)
    assert value == x*y
    return value, 2*w*ell+w


def cross(ell, x, y, u, v):
    a, ca = signed_product(ell, x, y)
    b, cb = signed_product(ell, u, v)
    lt = before(2*ell, abs(a), abs(b))
    gt = before(2*ell, abs(b), abs(a))
    equal = not lt and not gt and (a < 0) == (b < 0)
    assert equal == (x*y == u*v)
    return equal, ca+cb+4*ell


def row_test(ell, u, v, pivot):
    if pivot is None:
        assert not any(u)
        return True, 0
    assert u[pivot]
    tests = [cross(ell, u[pivot], b, a, v[pivot]) for a, b in zip(u, v, strict=True)]
    return all(ok for ok, _ in tests), sum(cost for _, cost in tests)


def all_minors(u, v):
    return all(u[i]*v[j] == u[j]*v[i] for i, j in product(range(len(u)), repeat=2))


def plan(rows, order, ell, stats):
    n, h = len(order), len(rows)
    coords = list(product(range(h), order))
    flags, pivots = {}, {}
    viable = h <= n
    for i, row in enumerate(rows):
        pivot = None
        for x in order:
            flag = adc(ell, abs(row[x]), (1 << ell)-1) >> ell
            assert flag == int(row[x] != 0)
            flags[i, x] = flag
            if flag and pivot is None:
                pivot = x
        pivots[i] = pivot
        viable &= pivot is not None
    active = sum(flags.values())
    stats.update(cases=1, entries=n*h, active=active, row_sums=h,
                 probe_units=n*h*(2*ell+19)+1, guard_units=h*(n+1)+1)
    if not viable:
        stats.update(rejected=1, skipped_active=active)
        return active, {}, []

    leaders, columns = {0: 0, 1: 1}, 0
    for i in range(2, h):
        matches = []
        for j in range(2, h):
            ok, cost = row_test(ell, rows[i], rows[j], pivots[i])
            assert ok == all_minors(rows[i], rows[j])
            if ok:
                matches.append(j)
            columns += cost
        leaders[i] = min(matches)
    assert columns == (h-2)**2*n*(8*ell**2+8*ell)
    assert all(leaders[j] == j for j in leaders.values())
    keys = [(i, x) for i, x in coords if flags[i, x] and leaders[i] == i]
    assert len(set(keys)) == len(keys) and 0 < len(keys) <= active
    assert (len(keys) < active) == (len(set(leaders.values())) < h)
    stats.update(row_columns=columns, key_units=n*h*(2*c(n*h+1)+1),
                 collapsed=active-len(keys), compact=len(keys), strict=len(keys) < active)
    return active, leaders, keys


def lines(s, width, x):
    assert 0 <= x < 1 << width
    outputs = [0]*s
    forks = 0
    for j in range(width):
        bit = x >> j & 1
        for i in range(s):
            if i+1 < s:
                tap, bit = bit, bit
                forks += 1
            else:
                tap = bit
            outputs[i] |= tap << j
    assert outputs == [x]*s and forks == width*max(0, s-1)
    return outputs, forks


def prepare(b, k, radius, m, q, s):
    plus, times = field_words(b, q)
    shift, r = times(1, k, radius), times(1, k, m)
    inverse = 1
    for i in reversed(range(b)):
        inverse = times(times(inverse, b, inverse), b, r if (q-2) >> i & 1 else 1)
    assert shift == radius % q and inverse*m % q == 1
    ports = [lines(s, w, x) for w, x in ((k, m), (b+1, q), (b, shift), (b, inverse))]
    copies = sum(forks for _, forks in ports)
    assert copies == (k+3*b+1)*max(0, s-1)
    return plus, times, zip(*(xs for xs, _ in ports), strict=True), copies


def solve(b, k, qs, read_at, radius, keys, exact, stats):
    t, s = len(qs), len(keys)
    bank = ShiftBank(b, b*t, (1 << (b*t))-1, rev=True)
    bank.load(qs, 0)
    assert s and 2*b+1 <= k and b*t+1 <= k
    reduction, mul = 4*(b+1)*k, 4*(b+1)*b
    setup, common = 2*reduction+2*b*mul, 2*k*(b+1)
    private = reduction+4*(b+1)+2*mul+2*k*b+k
    scalar = 3*reduction+4*(b+1)+(2*b+2)*mul+2*k*b+k+common
    assert setup+common+private == scalar and setup > k+3*b+1

    m, values = 1, dict.fromkeys(keys, 0)
    i, copies, columns = t, 0, 0
    while True:
        assert bank.u == sum((q-1) << (b*j) for j, q in enumerate(reversed(qs[:i])))
        assert m == prod(qs[i:]) and m < 1 << (b*(t-i)+1)
        for pin, x in values.items():
            assert x == (exact[pin]+radius) % m
        stats.update(cuts=1, partial_values=s)
        q = bank.take(0)
        if q is None:
            assert i == 0
            break
        assert i and q == qs[i-1]
        read = read_at(q)
        plus, times, ports, forks = prepare(b, k, radius, m, q, s)
        copies += forks
        columns += setup
        stats.update(reciprocals=1)
        for pin, (old, prime, shift, inv) in zip(keys, ports, strict=True):
            x, y = values[pin], read(pin)
            assert prime == q and y == exact[pin] % q
            z = times(1, k, x)
            delta = plus(plus(y, shift), times(z, b, prime-1))
            d = times(delta, b, inv)
            assert d == digit(b, k, radius, m, x, q, y)
            values[pin] = adc(k, x, wide(k, old, b, d))
            columns += private
            stats.update(queries=1, at_two=q == 2)
        m = wide(k, m, b+1, q)
        columns += common
        i -= 1
    columns += s*k
    prior = t*(common+s*(scalar-common))+s*k
    assert prior-columns == t*(s-1)*setup
    assert copies == t*(s-1)*(k+3*b+1)
    assert prior-(columns+copies) == t*(s-1)*(setup-(k+3*b+1))
    assert s*(t*scalar+k)-(columns+copies) == t*(s-1)*(setup+common-(k+3*b+1))
    assert sum(bank.bill.values()) == t*(14*b*t+4*b+6)+5*b+6
    stats.update(streams=1, openings=t, previous_same_keys=prior, crt_columns=columns,
                 copies=copies, net_saved=prior-columns-copies,
                 transport=sum(bank.bill.values())+(s+1)*k*(2*t+1)+s*k)
    return {pin: finish(k, radius, x) for pin, x in values.items()}


def check(graph, order, rows, tensor, stats):
    n, h = len(graph), len(rows)
    assert sorted(order) == list(range(n)) and all(x not in graph[x] for x in order)
    assert h >= 2 and all(len(row) == n for row in rows)
    total, exact = literal(graph, order, rows)
    bound = max([1]+[abs(x) for row in rows for x in row])
    radius = (n*bound)**h
    active, leaders, keys = plan(rows, order, c(bound+1), stats)
    rounds = c(2*radius+1)
    stats.update(old_queries=active*rounds, old_openings=rounds if active else 0)
    if keys:
        counts = Counter()
        b, k, qs, reader = opening_reader(graph, order, rows, bound, radius, tensor, counts)
        results = solve(b, k, qs, reader, radius, keys, exact, stats)
        assert counts['writes'] == counts['reservations'] == 1
        assert counts['openings'] == rounds
        answer = {(i, x): results.get((leaders[i], x), 0) for i, x in product(range(h), order)}
        stats.update(reused_nonzero=sum(v != 0 and leaders[i] != i for (i, _), v in answer.items()))
    else:
        answer = dict.fromkeys(product(range(h), order), 0)
    assert len(answer) == n*h and all(v == exact[j] for j, v in answer.items())
    assert all(sum(answer[i, x] for x in order) == total for i in range(h))
    stats.update(cancellation=not total and any(answer.values()), negative=sum(v < 0 for v in answer.values()))
    check_output(answer, radius, stats)


def check_all_hosts():
    """Isolate the exchange lemma on every loopless directed four-vertex host."""
    order = (3, 0, 1, 2)
    rows = [[1, -2, 1, 0], [1, 2, 1, 1], [0, 1, -1, 2], [0, -2, 2, -4]]
    _, leaders, keys = plan(rows, order, 3, Counter())
    assert leaders == {0: 0, 1: 1, 2: 2, 3: 2}
    arcs = [(x, y) for x in order for y in order if x != y]
    nonzero, cancelled = 0, 0
    for mask in range(1 << len(arcs)):
        graph = [[] for _ in order]
        for bit, (x, y) in enumerate(arcs):
            if mask >> bit & 1:
                graph[x].append(y)
        total, exact = literal(graph, order, rows)
        kept = {pin: exact[pin] for pin in keys}
        for i, x in product(range(4), order):
            assert exact[i, x] == kept.get((leaders[i], x), 0)
        nonzero += any(exact[3, x] for x in order)
        cancelled += total == 0 and any(exact.values())
    assert nonzero and cancelled
    print('directed hosts', 1 << len(arcs), 'nonzero reused rows', nonzero, 'cancellations', cancelled)


def main():
    # Include signed zero, no pivot, no wires and the prime with a high carry.
    for args in product(range(-3, 4), repeat=4):
        assert cross(2, *args)[1] == 48
    for u in product(range(-2, 3), repeat=3):
        pivot = next((i for i in range(3) if u[i]), None)
        for v in product(range(-2, 3), repeat=3):
            ok, cost = row_test(2, u, v, pivot)
            assert ok == all_minors(u, v) and cost == (0 if pivot is None else 144)
    for s in range(8):
        _, _, ports, forks = prepare(1, 3, 3, 1, 2, s)
        assert list(ports) == [(1, 2, 1, 1)]*s and forks == 7*max(0, s-1)

    check_all_hosts()
    stats, tensor = Counter(), coefficients()
    for graph, order, rows in (*cases(), *more_cases()):
        check(graph, order, rows, tensor, stats)
    assert stats['entries'] == stats['output_words']
    assert stats['cases'] == stats['streams']+stats['rejected'] == stats['final_tests']
    assert stats['active'] == stats['compact']+stats['skipped_active']+stats['collapsed']
    assert stats['cuts'] == stats['streams']+stats['openings']
    assert stats['partial_values'] == stats['compact']+stats['queries']
    assert stats['reciprocals'] == stats['openings'] < stats['queries'] < stats['old_queries']
    assert all(stats[k] for k in ('strict', 'rejected', 'at_two', 'negative', 'cancellation',
                                  'reused_nonzero', 'net_saved'))
    print('compact injection profiles', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
