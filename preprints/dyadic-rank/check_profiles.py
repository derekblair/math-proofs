"""Signed injection profiles. Run with python3 -B and assertions enabled.

Compare pinning in the modular sieve to literal integer assignments.
The checker shares each host opening across pins. The bound in the
paper pays for a separate opening in every solve.
"""
from collections import Counter
from itertools import permutations, product
from math import prod

from check_archive import bank, c, search
from check_controller import finish, update
from check_direct import adc, write
from check_inverse import current_edges
from check_measured import contract, sieve
from check_ram import Engine, Ram
from check_shift import ShiftBank, transport
from check_tiled import coefficients


def check_profiles(graph, order, rows, tensor, stats):
    n, p = len(order), len(rows)-2
    roles = range(p+2)
    M = max(1, max((abs(x) for row in rows for x in row), default=0))
    assert sorted(order) == list(range(n)) and all(i not in graph[i] for i in order)
    A = [[int(y in row) for y in range(n)] for row in graph]
    total = 0
    exact = Counter()
    for assignment in permutations(order, p+2):
        x, y, *middle = assignment
        if all(A[x][z] and A[z][y] for z in middle):
            value = prod(rows[i][v] for i, v in enumerate(assignment))
            total += value
            for i, v in enumerate(assignment):
                exact[i, v] += value
            stats.update(assignments=1, vanishing=value == 0)
    stats.update(cases=1, empty=not n, cancellation=not total and any(exact.values()))
    if not n:
        assert total == 0
        return

    counts = Counter()
    archive, old = write(graph, order, 16, counts, reserve=True)
    directory, tape, _, size = archive
    r = max([1]+[len(record[3]) for record in directory])
    D = prod(record[2] for record in directory)
    radius, H = (n*M)**(2+p), c(n)
    rounds = 2+(H+c(M))*(2+p)
    b = c(search(rounds+2*H**2*n))
    k, t = b*rounds+1, c(2*radius+1)
    qs = [q for q in bank(n) if D % q][:t]
    assert len(qs) == t and 2*radius < prod(qs)
    ram = Ram(c(2+256*n*n), len(tape), size-len(tape))
    addr = max(16, c(H*n*n+2+256*n*n))
    pins = list(product(roles, order))
    residues = {}
    for q in reversed(qs):
        edge = current_edges(graph, archive, old, ram, Engine(n, q, b, tensor, counts), addr)
        for s, a in pins:
            marked = list(rows)
            marked[s] = [x if j == a else 0 for j, x in enumerate(rows[s])]
            u, v, *ws = marked

            def leaf(zs):
                return contract(order, A, edge, u, v, [[z] for z in zs], False, q, r, counts)

            y = sieve(ws, leaf, q, b, n)[0]
            assert y == exact[s, a] % q
            residues[s, a, q] = y
            stats.update(residues=1, at_two=q == 2)

    results, supported = {}, {}
    ell = c(M+1)
    for s, a in pins:
        magnitude = abs(rows[s][a])
        carry = adc(ell, magnitude, (1 << ell)-1) >> ell
        assert carry == int(rows[s][a] != 0)
        stats.update(probes=1, skipped=1-carry, active=carry)
        if not carry:
            supported[s, a] = 0
    for s, a in pins:
        reg = ShiftBank(b, b*t, ((s+1)*(a+7)) % (1 << (b*t)))
        reg.load(qs, k)
        m, x = 1, 0
        while (q := reg.take(k)) is not None:
            m, x = update(b, k, radius, m, x, q, residues[s, a, q])
        assert sum(reg.bill.values()) == transport(b, k, t)
        value = finish(k, radius, x)
        assert m == prod(qs) and value == exact[s, a]
        assert rows[s][a] or value == 0
        results[s, a] = value
        if (s, a) not in supported:
            supported[s, a] = value
        stats.update(entries=1, zero=value == 0, negative=value < 0, positive=value > 0)
    assert supported == results
    for s in roles:
        assert sum(results[s, a] for a in order) == total
        stats.update(row_sums=1)


def main():
    tensor, stats = coefficients(), Counter()
    check_profiles([], (), [[], []], tensor, stats)
    check_profiles([[]], (0,), [[1], [-1], [2]], tensor, stats)
    check_profiles([[], []], (1, 0), [[1, -1], [1, 1]], tensor, stats)
    check_profiles([[1, 2], [2], []], (2, 0, 1),
                   [[-2, 1, 0], [2, 1, 2], [1, 1, -2]], tensor, stats)
    check_profiles([[1, 2], [3], [3], [0]], (3, 1, 0, 2),
                   [[1, -1, 0, 2], [0, 1, 2, -1], [1, 2, -1, 0], [1, 1, 2, 1]], tensor, stats)
    complete = [[j for j in range(5) if j != i] for i in range(5)]
    w = [[1, 0, -2, 2, 1], [1, -1, 2, -1, 1], [0, 1, 1, -1, 1],
         [-1, 2, -1, 1, 0], [1, 1, 1, 1, 1]]
    check_profiles(complete, (2, 4, 1, 0, 3), w, tensor, stats)
    assert stats['entries'] == sum(stats[k] for k in ('zero', 'negative', 'positive'))
    assert stats['entries'] == stats['probes'] == stats['skipped']+stats['active']
    assert 0 < stats['skipped'] < stats['zero']
    assert all(stats[k] for k in ('empty', 'zero', 'negative', 'positive', 'cancellation',
                                  'vanishing', 'at_two'))
    print('pinned injection profiles', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
