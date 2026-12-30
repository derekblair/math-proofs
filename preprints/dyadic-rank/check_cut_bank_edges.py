"""Run with python3 -B. Expand unsorted pairs in the input bank.

The two sweeps only require the bank, dimensions and scalar registers.
The observer, which can see the original tape, checks every boundary.
The final example passes the consumed storage to the signed slab test.
"""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random
from unittest.mock import patch

from check_bias_readback import adc
from check_cut_bank_linked import readback
from check_cut_records import dirty
import check_cut_bank_reserve as reserve


def layout(n, e):
    a = 2*((1+3*(n+1+e+n)).bit_length()+1)
    return a, 1+(n+1)*a, 1+(n+1)*a+(e+n)*(2*a+1)


def unpack(n, e, a, w, mem, observe):
    """The price includes every address, both countdowns and all probes."""
    fee, radix = 0, 1 << a

    def plus(x, y, carry=0):
        nonlocal fee
        z, cost = adc(a, x, y, carry)
        fee += cost
        assert z < radix
        return z

    def minus(x, y):
        nonlocal fee
        z, cost = adc(a, x, radix-1-y, 1)
        fee += cost
        assert z >= radix
        return z-radix

    def times(x, b, y):
        assert y < 1 << b
        z = 0
        for bit in reversed(range(b)):
            z = plus(plus(z, z), x if y >> bit & 1 else 0)
        return z

    def get(pos, width):
        nonlocal fee
        val = 0
        for bit in range(width):
            val |= mem[pos] << bit
            fee += a+1
            pos = plus(pos, 1)
        return val

    def put(pos, width, x):
        nonlocal fee
        assert 0 <= x < 1 << width
        cur = pos
        for bit in range(width):
            mem[cur] = x >> bit & 1
            fee += a+1
            cur = plus(cur, 1)
        nxt = plus(pos, width)
        assert nxt == cur
        return nxt

    h, k, pair, cell = plus(n, 0, 1), plus(e, n), plus(w, w), plus(a, a, 1)
    start = plus(1, times(h, a, a))
    end = plus(start, times(k, a, pair))
    top = plus(start, times(k, a, cell))
    pos = 0
    fee += 1
    while h:
        pos = put(pos, a, 0)
        h = minus(h, 1)
        fee += 1
    assert pos+1 == start
    observe(k, end, top)
    fee += 1
    while k:
        end = minus(end, w)
        y = get(end, w)
        end = minus(end, w)
        x = get(end, w)
        top = minus(top, cell)
        head = times(a, w, x)
        old = get(head, a)
        pos = put(top, a, y)
        pos = put(pos, a, old)
        put(pos, 1, 0)
        put(head, a, top)
        k = minus(k, 1)
        fee += 1
        observe(k, end, top)
    assert end == top == start
    return fee


def exercise(n, records, mem, stats):
    e, w = len(records)-n, n.bit_length()
    a, start, size = layout(n, e)
    assert size <= len(mem) and size < 1 << a
    rows = [[] for _ in range(n+1)]
    pos = start
    for x, y in records:
        rows[x].append(y)
        for value in (x, y):
            mem[pos:pos+w] = bytes(value >> j & 1 for j in range(w))
            pos += w
    assert sorted(rows[n]) == list(range(n))
    before = bytes(mem)

    def load(i):
        return sum(mem[i+j] << j for j in range(a))

    def observe(k, end, top):
        assert end == start+k*2*w <= top == start+k*(2*a+1)
        assert mem[start-1:end] == before[start-1:end] and mem[size:] == before[size:]
        # Recover each live link independently from the physical record index.
        # Following the oracle below is quadratic, outside the measured pass.
        heads = [0]*(n+1)
        for i in range(len(records)-1, k-1, -1):
            x, y = records[i]
            p = start+i*(2*a+1)
            assert load(p) == y and load(p+a) == heads[x] and not mem[p+2*a]
            assert heads[x] == 0 or heads[x] > p
            heads[x] = p
        assert all(load(i*a) == v for i, v in enumerate(heads))
        stats.update(boundaries=1, overlap=k > 0 and end > top-(2*a+1))

    fee = unpack(n, e, a, w, mem, observe)
    f = lambda u: u*(2*a+1)+a
    insert = a+2*a*w+a*(2*a+1)+2*f(a)+f(1)+f(a)
    assert fee == (4*a+3*(2*a*a+a)+(n+1)*(f(a)+a+1)+2
                   +(e+n)*(2*f(w)+insert+a+1))
    packed = [1]*((2*n+e+1)*w+5)
    raw, order, _, fetch, writes = readback(rows[:-1], rows[n], a, mem, packed)
    stats.update(cases=1, records=e+n, exact=size == len(mem), fee=fee, read=fetch,
                 stamp=writes, input=2*w*(e+n), footprint=size,
                 repeats=sum(len(row)-len(set(row)) for row in raw))
    return raw, order


def census(rng, stats):
    # All directed edges (with replacement), permutation rows and interleavings.
    for n in range(4):
        edges = list(permutations(range(n), 2))
        for e in range(3):
            for seq in product(edges, repeat=e):
                for order in permutations(range(n)):
                    for slots in combinations(range(e+n), n):
                        a, b = iter(seq), iter(order)
                        records = [(n, next(b)) if i in slots else next(a) for i in range(n+e)]
                        size = layout(n, e)[2]
                        exercise(n, records, dirty(rng, size+7*(stats['cases'] % 2)), stats)
    assert stats['cases'] == 1+1+2*(1+2*3+4*6)+6*(1+6*4+36*10)


def boundaries(rng, stats):
    for n in [2**j+d for j in range(1, 7) for d in (-1, 0, 1)]:
        for e in (0, n+1, 3*n-1):
            records = [(0, n-1)]*e+[(n, i) for i in range(n)]
            rng.shuffle(records)
            exercise(n, records, dirty(rng, layout(n, e)[2]), stats)


def recycle(rng, stats):
    # Feed the actual decoded rows to the 18-prime signed example, then
    # overwrite their old cells with the working views. Record the overlap.
    raw = [[2, 3, 4, 2], [], [1, 1], [1], [1]]
    n = len(raw)
    records = [(x, y) for x, row in enumerate(raw) for y in row]
    for i in range(n):
        records.insert(2*i, (n, i))
    a, _, size = layout(n, len(records)-n)
    data = dirty(rng, 54080)
    decoded, order = exercise(n, records, data, stats)
    assert decoded == raw and order == list(range(n))
    view = bytes(data)
    original, calls = reserve.route, []

    def supply(rows, seq, ledger):
        assert rows == decoded and seq == order
        calls.append('route')
        return original(decoded, order, ledger)

    def reused(_, need):
        assert need == len(data)
        calls.append('storage')
        return data

    with patch.object(reserve, 'route', supply), patch.object(reserve, 'dirty', reused):
        reserve.signed(rng, stats)
    assert calls == ['route', 'storage']
    assert data[:13] == view[:13] and not any(data[13:size]) and any(view[13:size])
    stats.update(overwritten=size-13, saved=size, head_width=a)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for test in (census, boundaries, recycle):
        info = Counter()
        test(Random(182548), info)
        print(test.__name__, ' '.join(f'{k}={info[k]}' for k in sorted(info)), flush=True)
