"""Packed walk prefix, source directory and signed readback. Run python3 -B.

Scan each compact row in reverse order of last occurrence. This is the
tail-first order of StoredWalk.bins. Use stacks to issue the right folds
of StoredWalk.chain without recursion in the graph size. Python supplies
the fixed pattern, arithmetic, control and independent observations.
"""
from collections import Counter
from math import factorial, prod

from check_cut_bank_acquire import encode
from check_cut_bit_compiler import masses
from check_cut_bit_packed import Packed, Trace, reference
from check_cut_bit_rounds import odd_primes, partitions
from check_cut_bit_rows import Rows, reserve


def decode(word):
    labels = tuple(dict.fromkeys(reversed(word)))[::-1]
    return tuple(tuple(i for i, v in enumerate(word) if v == j) for j in labels)


def address(n, role, vertex):
    return 5+2*(role*n+vertex)


def issue(rows, t, m, table, k, word, cap, stats):
    n, d, p, q = rows.n, rows.d, rows.p, t.q
    groups = decode(word)
    b = len(groups)
    keys, node = n, 2*n
    mono, block = node+2*d, node+2*d+n
    pairs = block+p
    assert pairs+cap == table
    before = rows.mem.reads, m.reads, m.writes, t.records, t.products
    for y in range(n):
        m[y] = 0
    active = useful = visits = 0
    for x in range(n):
        fill = touched = 0
        for z in rows.row(x):
            for y in rows.row(z):
                visits += 1
                if y == x:
                    continue
                head = m[y]
                if not head:
                    assert touched < n
                    m[keys+touched] = y
                    touched += 1
                assert fill < d
                m[node+2*fill], m[node+2*fill+1] = z, head
                fill += 1
                m[y] = fill
        useful += fill
        for j in reversed(range(touched)):
            y = m[keys+j]
            start = m[y]
            m[y] = 0
            for r, roles in enumerate(groups):
                length, h = 0, start
                while h:
                    v = node+2*(h-1)
                    z, h = m[v], m[v+1]
                    term = 3
                    for i in reversed(roles):
                        term = t.gate(address(n, i+2, z), term, q)
                    assert length < n
                    m[mono+length] = term
                    length += 1
                s = 1
                for i in reversed(range(length)):
                    s = t.gate(m[mono+i], s)
                m[block+r] = s
            s = t.gate(address(n, 0, x), address(n, 1, y), q)
            for i in reversed(range(b)):
                s = t.gate(m[block+i], s, q)
            assert active < cap
            m[pairs+active] = s
            active += 1
    s = 1
    for j in reversed(range(active)):
        s = t.gate(m[pairs+j], s)
    mu = prod((-1)**(len(c)-1)*factorial(len(c)-1) for c in groups)
    m[table+2*k], m[table+2*k+1] = s, mu % q
    r, a, w, g, z = before
    assert active <= useful <= visits == cap
    assert rows.mem.reads-r == (2*n+3*d+cap)*m.width
    assert m.reads-a == ((1+3*b)*useful+(3+b)*active)*m.width
    assert m.writes-w == (n+(3+b)*useful+(3+b)*active+2)*m.width
    assert t.records-g == (p+b)*useful+(b+2)*active
    assert t.products-z == p*useful+(b+1)*active
    stats.update(branches=1, active=active, useful=useful, visits=visits)
    return s


def observe(t, out, sites, expected):
    """Independent observer. Read the byte buffer directly without side effects."""
    w, q = t.m.width, t.q
    data = t.m.data

    def get(i):
        start, offset = divmod(i*w, 8)
        word = int.from_bytes(data[start:start+(offset+w+7)//8], 'little')
        return (word >> offset) & ((1 << w)-1)

    j, grad = t.last, {out: 1}
    for _ in range(t.records):
        prev, x, y, c = (get(j-i) for i in (4, 3, 2, 1))
        z = grad.get(j, 0)
        grad[x] = (grad.get(x, 0)+z*(get(y) if c == q else 1)) % q
        grad[y] = (grad.get(y, 0)+z*(get(x) if c == q else c)) % q
        j = prev
    assert j == 0
    assert [get(out)]+[get(i)*grad.get(i, 0) % q for i in sites] == [a % q for a in expected]


def run(raw, p, weights, stats):
    n, width, limit = len(raw), 23, 2
    pairs = [(x, y) for x, row in enumerate(raw) for y in row]
    for i in range(n):
        pairs.insert(min(2*i, len(pairs)), (n, n-i-1))
    src = encode(n, limit, weights, pairs)
    rows = Rows(n, p, limit, src, width)
    cap = rows.survey()
    words = partitions(p)
    values, signed = masses(raw, p, weights, words), reference(raw, weights, p)
    size, length = len(weights), len(words)
    table = 3*n+2*rows.d+p+cap
    bound = 7+2*size+6*length*(1+(3*p+2)*cap)
    assert bound*width < 1 << width
    radius = (n*limit)**(p+2)
    count = (2*radius).bit_length()
    ceiling = 8*(count+2)*((count+1).bit_length()+1)
    primes = odd_primes(ceiling, count)
    bank = Packed(1+count*ceiling.bit_length())
    bank.append(1)
    for _ in signed:
        bank.append(0)
    first_bits = rows.bits
    for q in reversed(primes):
        r0 = rows.mem.reads
        t = Trace(q, width)
        m = reserve(width, table+2*length)
        assert t.leaf(0) == 1 and t.leaf(1) == 3
        sites = range(5, 5+2*size, 2)
        for j, i in enumerate(sites):
            x = t.leaf(rows.weight(j))
            assert x == i
        for k in reversed(range(length)):
            out = issue(rows, t, m, table, k, words[k], cap, stats)
            observe(t, out, sites, values[words[k]])
        before = m.reads
        out = t.leaf(0)
        for j in reversed(range(length)):
            out = t.gate(out, m[table+2*j], m[table+2*j+1])
        assert m.reads-before == 2*length*width
        g, z, a = t.records, t.products, t.m
        assert a.end == 7+2*size+6*g <= bound
        t.reverse(out)
        prefix = bank[0]
        inv = pow(prefix, -1, q)
        for i in range(size+1):
            v = a[out] if i == 0 else a[sites[i-1]]*a[sites[i-1]+1] % q
            assert v == signed[i] % q
            x = bank[i+1]
            bank[i+1] = x+prefix*((v+radius-x)*inv % q)
        bank[0] = prefix*q
        assert a.reads == (9*g+2*z+1+2*size)*width
        assert a.writes == (a.end+1+2*g)*width
        traffic = (a.reads+a.writes+m.reads+m.writes+rows.mem.reads-r0)//width
        # Six field operations per record. Reserve two additional reads
        # for every linear gate so all records have one common allowance.
        charge = traffic+6*g+2*(g-z)
        upper = 9+4*size+length*(3*n+3*rows.d+29+(61+81*p)*cap)
        assert charge <= upper
        stats.update(charge=charge, upper=upper, rounds=1, gates=g, products=z, marked=size*length,
                     scratch_reads=m.reads//width, scratch_writes=m.writes//width,
                     trace_reads=a.reads//width, trace_writes=a.writes//width)
    assert rows.bits-first_bits == count*size*rows.h
    assert prod(primes) > 2*radius
    assert [bank[j+1]-radius for j in range(size+1)] == signed
    assert bank.reads == (count*bank.end+size+1)*bank.width
    assert bank.writes == (count+1)*bank.end*bank.width
    stats.update(files=1, pins=size, negative=sum(x < 0 for x in signed[1:]),
                 source_bits=rows.bits, row_reads=rows.mem.reads//width,
                 row_writes=rows.mem.writes//width)
    print('walk', n, p, rows.e, rows.d, cap, bound, signed[0])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    stats = Counter()
    run([], 3, [], stats)
    run([[1, 1], [0]], 1, [1]*6, stats)
    run([[1, 2], [3], [3, 3], []], 2, [-1]*4+[1]*12, stats)
    run([[2, 3, 4, 2], [], [1, 1], [1], [1]], 3,
        [1]*5+[-1]*5+[0, 1, -2, 1, 1, 1, 0, 0, 2, 1, 1, 1, 2, -1, 1], stats)
    run([[1, 2, 3, 3, 4, 5], [3, 4, 5], [3, 4, 5], [5, 0], [5, 1], [2]], 4,
        [(-1)**(i//6+i%5) for i in range(36)], stats)
    print('totals', dict(stats))
