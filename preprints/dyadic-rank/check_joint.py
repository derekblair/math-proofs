"""Simultaneous signed profiles. Run with python3 -B and assertions enabled.

Compare every cut of a shared CRT with integer assignment sums. Check the
support probes and the cursor copy of staged output words separately. The
charges exclude indexing, staging, broadcasts and pin construction.
"""
from collections import Counter
from itertools import permutations, product
from math import prod

from check_archive import bank, c, search
from check_controller import digit, finish, wide
from check_direct import adc, before, write
from check_inverse import current_edges
from check_measured import contract, sieve
from check_ram import Engine, Ram
from check_shift import ShiftBank, transport
from check_tiled import coefficients


def cases():
    # The six inputs of check_profiles, followed by support and list edge cases.
    yield [], (), [[], []]
    yield [[]], (0,), [[1], [-1], [2]]
    yield [[], []], (1, 0), [[1, -1], [1, 1]]
    yield [[1, 2], [2], []], (2, 0, 1), [[-2, 1, 0], [2, 1, 2], [1, 1, -2]]
    yield ([[1, 2], [3], [3], [0]], (3, 1, 0, 2),
           [[1, -1, 0, 2], [0, 1, 2, -1], [1, 2, -1, 0], [1, 1, 2, 1]])
    complete = [[j for j in range(5) if j != i] for i in range(5)]
    yield (complete, (2, 4, 1, 0, 3),
           [[1, 0, -2, 2, 1], [1, -1, 2, -1, 1], [0, 1, 1, -1, 1],
            [-1, 2, -1, 1, 0], [1, 1, 1, 1, 1]])
    yield [[1], [2], []], (1, 2, 0), [[0]*3 for _ in range(3)]
    yield [[1], []], (0, 1), [[0, 0], [0, -3]]
    yield [[2, 1, 2], [2, 2], []], (2, 1, 0), [[-3, 0, 1], [0, 0, 3], [0, 2, 1]]


def literal(graph, order, rows):
    total, exact = 0, Counter()
    for assignment in permutations(order, len(rows)):
        x, y, *middle = assignment
        if all(z in graph[x] and y in graph[z] for z in middle):
            value = prod(row[v] for row, v in zip(rows, assignment, strict=True))
            total += value
            for pin in enumerate(assignment):
                exact[pin] += value
    return total, exact


def residue(pin, rows, order, adjacency, edges, q, b, rank, counts):
    role, vertex = pin
    masked = list(rows)
    masked[role] = [x if j == vertex else 0 for j, x in enumerate(rows[role])]
    u, v, *middle = masked

    def leaf(zs):
        return contract(order, adjacency, edges, u, v, [[z] for z in zs], False,
                        q, rank, counts)

    return sieve(middle, leaf, q, b, len(order))[0]


def account(b, k, t, s, bill, stats):
    """Compare the observed schedule with s independent scalar schedules."""
    base = t*(14*b*t + 4*b + 6) + 5*b + 6
    shared = 2*k*(b+1)
    fee = 12*(b+1)*k + 4*(b+1) + (2*b+2)*4*(b+1)*b + 2*k*b + k + shared
    assert bill['bank'] == base
    traffic = bill['bank'] + bill['registers']
    columns = bill['common'] + bill['private'] + bill['decode']
    assert traffic == base + k*(s+1) + 2*k*(s+1)*t + k*s
    assert columns == t*(shared + s*(fee-shared)) + k*s
    repeated = s*transport(b, k, t)
    scalar = s*(t*fee + k)
    assert s > 0
    assert repeated - traffic == (s-1)*(base + k*(2*t+1))
    assert scalar - columns == (s-1)*t*shared
    stats.update(transport=traffic, repeated_transport=repeated,
                 columns=columns, repeated_columns=scalar)


def check_output(answer, radius, stats):
    """Use one fixed order and its inverse for the shape equivalence."""
    keys = sorted(answer)
    m, bits = len(keys), c(radius+1)+1
    offset = 1 << (bits-1)
    src = [answer[j]+offset for j in keys]
    assert all(0 <= x < 1 << bits for x in src)
    dest, i, j, units, width = [], 0, 0, 0, c(m+1)
    while True:
        units += width+1
        if not before(width, i, m):
            break
        assert i == j == len(dest) < m
        dest.append(src[i])
        i, j = adc(width, i, 1), adc(width, j, 1)
        units += 2*width + 2*(bits+width+1)
    assert i == j == len(dest) == m
    assert units == m*(2*(bits+width+1)+3*width+1)+width+1
    assert {key: x-offset for key, x in zip(keys, dest, strict=True)} == answer
    stats.update(output_words=m, output_bits=m*bits, copy_units=units, final_tests=1)


def opening_reader(graph, order, rows, bound, radius, tensor, counts):
    """Prepare one host and return a per-prime reader for any selected pins."""
    n, roles = len(graph), len(rows)
    archive, old = write(graph, order, 16, counts, reserve=True)
    directory, tape, _, size = archive
    rank = max([1] + [len(record[3]) for record in directory])
    divisor = prod(record[2] for record in directory)
    adjacency = [[int(j in row) for j in range(n)] for row in graph]
    ram = Ram(c(2+256*n*n), len(tape), size-len(tape))
    addr = max(16, c(c(n)*n*n+2+256*n*n))
    rounds, t = 2+(c(n)+c(bound))*roles, c(2*radius+1)
    b = c(search(rounds+2*c(n)**2*n))
    k, width = b*rounds+1, b*t
    qs = [q for q in bank(n) if divisor % q][:t]
    assert len(qs) == t and 2*radius < prod(qs) and width+1 <= k

    def open_at(q):
        assert divisor % q
        edges = current_edges(graph, archive, old, ram, Engine(n, q, b, tensor, counts), addr)
        counts.update(openings=1)
        return lambda pin: residue(pin, rows, order, adjacency, edges, q, b, rank, counts)

    return b, k, qs, open_at


def check_joint(graph, order, rows, tensor, stats):
    n, roles = len(graph), len(rows)
    assert sorted(order) == list(range(n)) and all(i not in graph[i] for i in order)
    assert roles >= 2 and all(len(row) == n for row in rows)
    total, exact = literal(graph, order, rows)
    bound = max(1, max((abs(x) for row in rows for x in row), default=0))
    ell = c(bound+1)
    values, answer, probes = {}, {}, 1
    for pin in product(range(roles), order):
        role, vertex = pin
        weight = rows[role][vertex]
        carry = adc(ell, abs(weight), (1 << ell)-1) >> ell
        assert carry == int(weight != 0)
        if carry:
            values[pin] = 0
        else:
            answer[pin] = 0
        stats.update(probes=1, skipped=1-carry)
        probes += (ell+1+16+1)+ell+1
    s = len(values)
    radius = (n*bound)**roles
    assert probes == n*roles*(2*ell+19)+1
    stats.update(probe_units=probes, cases=1, entries=n*roles, row_sums=roles, active=s,
                 empty=not n, no_active=bool(n and not s), single=s == 1)
    if not values:
        assert len(answer) == n*roles and total == 0
        assert all(x == exact[j] == 0 for j, x in answer.items())
        assert all(sum(answer[i, j] for j in order) == total for i in range(roles))
        check_output(answer, radius, stats)
        return

    counts = Counter()
    b, k, qs, open_at = opening_reader(graph, order, rows, bound, radius, tensor, counts)
    t, width = len(qs), b*len(qs)
    storage = width+(s+1)*k+1
    assert storage <= (s+2)*k

    # Width zero in load/take suppresses the scalar CRT traffic. Charge the
    # vector registers separately at their actual width, including the seed.
    reg = ShiftBank(b, width, (1 << width)-1, rev=True)
    reg.load(qs, 0)
    m, bill = 1, Counter(registers=k*(s+1))
    digit_fee = 3*4*(b+1)*k + 2*2*(b+1) + (2*b+2)*4*(b+1)*b
    i = t
    while True:
        # i and the products below are observers. The low-cell carry stops the run.
        assert reg.rev and reg.u == sum((q-1) << (b*j) for j, q in enumerate(reversed(qs[:i])))
        assert m == prod(qs[i:]) and 0 < m < 1 << (b*(t-i)+1) <= 1 << k
        for pin, x in values.items():
            assert 0 <= x < m and x == (exact[pin]+radius) % m
        stats.update(cuts=1, partial_values=s)
        q = reg.take(0)
        if q is None:
            assert i == 0 and reg.u == 0
            break
        assert i > 0 and q == qs[i-1]
        read = open_at(q)
        bill.update(registers=2*k*(s+1))
        for pin, x in values.items():
            y = read(pin)
            assert y == exact[pin] % q
            d = digit(b, k, radius, m, x, q, y)
            assert 0 <= d < q
            values[pin] = adc(k, x, wide(k, m, b, d))
            bill.update(private=digit_fee+2*k*b+k)
            counts.update(residues=1, at_two=q == 2)
        # Every digit above used the old m. Update the common modulus exactly once.
        m = wide(k, m, b+1, q)
        bill.update(common=2*k*(b+1))
        counts.update(products=1)
        i -= 1

    for pin, x in values.items():
        answer[pin] = finish(k, radius, x)
        bill.update(registers=k, decode=k)
    assert answer == {pin: exact[pin] for pin in product(range(roles), order)}
    check_output(answer, radius, stats)
    for role in range(roles):
        assert sum(answer[role, j] for j in order) == total
    assert counts['writes'] == counts['reservations'] == 1
    assert counts['openings'] == counts['products'] == t and counts['residues'] == s*t
    assert reg.bill['registers'] == 0 and reg.bill['tests'] == 2*t+2
    bill.update(bank=sum(reg.bill.values()))
    account(b, k, t, s, bill, stats)
    stats.update(streams=1, openings=t,
                 products=t, repeated_openings=s*t, residues=counts['residues'],
                 at_two=counts['at_two'], cancellation=not total and any(answer.values()),
                 negative=sum(x < 0 for x in answer.values()),
                 positive=sum(x > 0 for x in answer.values()))
    stats['peak_bits'] = max(stats['peak_bits'], storage)


def main():
    tensor, stats = coefficients(), Counter()
    for graph, order, rows in cases():
        check_joint(graph, order, rows, tensor, stats)
    assert stats['entries'] == stats['probes'] == stats['active'] + stats['skipped']
    assert stats['output_words'] == stats['entries']
    assert stats['final_tests'] == stats['cases']
    assert stats['cuts'] == stats['streams'] + stats['openings']
    assert stats['partial_values'] == stats['active'] + stats['residues']
    assert all(stats[k] for k in ('empty', 'no_active', 'single', 'cancellation',
                                  'negative', 'positive', 'at_two'))
    for key in ('openings', 'transport', 'columns'):
        stats[key+'_saved'] = stats['repeated_'+key] - stats[key]
        assert stats[key+'_saved'] > 0
    print('joint injection profiles', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
