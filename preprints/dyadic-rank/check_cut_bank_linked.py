"""Run with python3 -B. Stream linked inputs directly into the shared bank.

The shuffled fixture may intern suffixes across rows, including the order.
Charge the promised-image reader and output writes, including each revisit
of a shared suffix. Separately exercise the unshared source writer on a
dirty bank and count its cell and header writes from available values.
"""
from collections import Counter
from itertools import permutations, product
from random import Random
from unittest.mock import patch

import check_cut_bank_input as packed
from check_bias_readback import adc


def fixture(raw, order, rng, shared, high):
    """Build the logical chains first, then assign absolute bit addresses."""
    cells, heads, slots = [], [], {}
    for row in raw+[order]:
        tail = 0
        for value in reversed(row):
            key = value, tail
            if not shared or key not in slots:
                cells.append(key)
                slots[key] = len(cells)
            tail = slots[key]
        heads.append(tail)
    a = len(raw).bit_length()
    while len(heads)*a+len(cells)*(2*a+1) >= 1 << a:
        a += 1
    start = (1 << a)-1-len(cells)*(2*a+1) if high else len(heads)*a
    end = start+len(cells)*(2*a+1)
    assert len(heads)*a <= start <= end < 1 << a
    places = list(range(start, end, 2*a+1))
    rng.shuffle(places)
    addr = [0]+places
    src = bytearray(x & 1 for x in rng.randbytes(end))

    def store(pos, value):
        assert pos+a <= end and 0 <= value < 1 << a
        src[pos:pos+a] = bytes(value >> j & 1 for j in range(a))

    for i, head in enumerate(heads):
        store(i*a, addr[head])
    for pos, (x, tail) in zip(places, cells, strict=True):
        store(pos, x)
        store(pos+a, addr[tail])
        src[pos+2*a] = 0
    return a, bytes(src), len(cells)


def stream(n, e, a, src, data):
    """Each successful nonzero test writes one vertex, each null one stop."""
    base, end = (n+e)*n.bit_length(), (2*n+e+1)*n.bit_length()
    graph, perm = packed.view(n, base, data), packed.view(n, end, data)
    fee = 0

    def add(x, y):
        nonlocal fee
        z, cols = adc(a, x, y)
        fee += cols
        assert z < 1 << a
        return z

    def fetch(pos):
        nonlocal fee
        word = 0
        for bit in range(a):
            word |= src[pos] << bit
            fee += a+1
            pos = add(pos, 1)
        return word

    cursor = out = 0
    for i in range(n+1):
        target, fuel = (graph, e+1) if i < n else (perm, n+1)
        if i == n:
            assert out == base
        head = fetch(cursor)
        cursor = add(cursor, a)
        fee += 1
        for _ in range(fuel):
            z, cols = adc(a, head, (1 << a)-1)
            fee += cols+1
            if not z >> a:
                out = target.transfer(out, n)
                break
            value = fetch(add(head, 0))
            head = fetch(add(head, a))
            test, cols = adc(a, value, (1 << a)-1-n, 1)
            fee += cols+1
            assert not test >> a
            out = target.transfer(out, value)
        else:
            raise AssertionError('Valid chain exhausted its fuel before the null')
    assert cursor == (n+1)*a and out == end
    return fee, graph.cost+perm.cost


def readback(raw, order, a, src, data):
    n, e = len(raw), sum(map(len, raw))
    before = data[:]
    fee, stamp = stream(n, e, a, src, data)
    field = a*(2*a+1)+a
    link = 2*(a+1+field)
    assert fee == (n+1)*(field+1+a+1)+(e+n)*link
    ref = packed.words(n, raw+[order])
    end, base = len(ref), (n+e)*n.bit_length()
    assert data == ref+before[end:]
    graph, perm = packed.view(n, base, data), packed.view(n, end, data)
    assert stamp == (n+e)*graph.stamp+(n+1)*perm.stamp
    decoded, pos = packed.scan(perm, base, n+1)
    assert pos == end and decoded == order
    valid, _ = packed.validate(n, decoded, base, perm)
    assert valid
    pos, rows = 0, []
    for _ in range(n):
        row, pos = packed.scan(graph, pos, e+1)
        rows.append(row)
    assert rows == raw and pos == base and data[end:] == before[end:]
    return rows, decoded, end, fee, stamp


def check(raw, order, data, rng, stats, shared, high):
    n, e = len(raw), sum(map(len, raw))
    a, src, cells = fixture(raw, order, rng, shared, high)
    rows, decoded, end, fee, stamp = readback(raw, order, a, src, data)
    assert cells <= e+n and (shared or cells == e+n)
    stats.update(images=1, exact=end == len(data), high=high, zero_width=a == 0,
                 empty=sum(not row for row in raw), repeats=e-sum(len(set(row)) for row in raw),
                 cells=cells, revisits=e+n-cells, reads=e+n, heads=n+1,
                 source_bits=len(src), bits=end, access=fee, writes=stamp)
    return rows, decoded


def make(raw, order, a, src):
    """Allocate from the tail of each list, then write the head vector."""
    cost = 0

    def push(pos, w, value):
        nonlocal cost
        assert 0 <= value < 1 << w
        cursor = pos
        for bit in range(w):
            src[cursor] = value >> bit & 1
            cursor, cols = adc(a, cursor, 1)
            cost += a+1+cols
        end, cols = adc(a, pos, w)
        cost += cols
        assert cursor == end < 1 << a
        return end

    heads = []
    nxt = 1+(len(raw)+1)*a
    for row in reversed(raw+[order]):
        head = 0
        for value in reversed(row):
            root = nxt
            nxt = push(nxt, a, value)
            nxt = push(nxt, a, head)
            nxt = push(nxt, 1, 0)
            head = root
        heads.append(head)
    cursor = 0
    for head in reversed(heads):
        cursor = push(cursor, a, head)
    assert cursor == (len(raw)+1)*a
    return nxt, cost


def unshared(rng, stats):
    """Check the stated width and the smallest width admitting each layout."""
    for n in [0, 1, 2]+[2**k+d for k in range(2, 7) for d in (-1, 0, 1)]:
        order = rng.sample(range(n), n)
        cases = [[[] for _ in range(n)]]
        if n:
            cases += [[[0]*(2*n+1)]+[[] for _ in range(n-1)],
                      [rng.choices(range(n), k=rng.randrange(7)) for _ in range(n)]]
        for raw in cases:
            e = sum(map(len, raw))
            wide = 2*((1+3*(n+1+e+n)).bit_length()+1)
            small = next(a for a in range(wide+1) if n <= 1 << a
                         and 1+(n+1)*a+(e+n)*(2*a+1) < 1 << a)
            for a in (small, wide):
                gap, stride = (n+1)*a, 2*a+1
                size = 1+gap+(e+n)*stride
                assert n <= 1 << a and size < 1 << a
                extra = 13*((stats['images']//2+n+(a == wide)) % 2)
                src = bytearray(x & 1 for x in rng.randbytes(size+extra))
                old = bytes(src)
                end, cost = make(raw, order, a, src)
                assert end == size and src[gap] == old[gap] and src[end:] == old[end:]
                field = a*(2*a+1)+a
                assert cost == (e+n)*(2*field+3*a+1)+(n+1)*field

                def word(pos):
                    return sum(src[pos+j] << j for j in range(a))

                # Walk down from the exclusive end, independent of stored pointers.
                pos = end
                for i, row in enumerate(raw+[order]):
                    assert word(i*a) == (pos-stride if row else 0)
                    for j, value in enumerate(row):
                        pos -= stride
                        assert word(pos) == value and src[pos+2*a] == 0
                        assert word(pos+a) == (pos-stride if j+1 < len(row) else 0)
                assert pos == gap+1
                data = [rng.randrange(2) for _ in range((2*n+e+1)*n.bit_length()+extra)]
                _, _, bits, fee, stamp = readback(raw, order, a, bytes(src), data)
                stats.update(images=1, exact=extra == 0, prescribed=a == wide,
                             cells=e+n, heads=n+1, source_bits=size, build=cost,
                             bits=bits, access=fee, writes=stamp)


def census(rng, stats):
    """All loopless ordered rows of length at most two, all permutations."""
    for n in range(4):
        choices = []
        for x in range(n):
            ys = [y for y in range(n) if y != x]
            choices.append([list(row) for k in range(3) for row in product(ys, repeat=k)])
        for rows in product(*choices):
            end = (2*n+sum(map(len, rows))+1)*n.bit_length()
            for seq in permutations(range(n)):
                for shared in (False, True):
                    high = bool((stats['images']//2) % 2)
                    data = [rng.randrange(2) for _ in range(end+7*(shared != high))]
                    check(list(rows), list(seq), data, rng, stats, shared, high)
    assert stats['images'] == 2*(1+1+9*2+7**3*6)
    assert stats['revisits'] and stats['zero_width'] and stats['repeats']


def boundaries(rng, stats):
    """Stress long chains, common suffixes and shifts in both cursor widths."""
    for k in range(2, 7):
        for n in (2**k-1, 2**k, 2**k+1):
            order = rng.sample(range(n), n)
            for raw in ([[] for _ in range(n)], [[1]*(2*n+1)]+[[] for _ in range(n-1)],
                        [order[1:] if x == order[0] else [order[0]]*5 for x in range(n)]):
                end = (2*n+sum(map(len, raw))+1)*n.bit_length()
                for high in (False, True):
                    data = [rng.randrange(2) for _ in range(end+11*high)]
                    check(raw, order, data, rng, stats, True, high)


def signed(rng, stats):
    """Supply the 17-prime example from a single read-only linked image."""
    def loaded(raw, order, data, _):
        return check(raw, order, data, rng, stats, True, True)

    with patch.object(packed, 'roundtrip', loaded):
        packed.signed(rng, stats)
    assert stats['images'] == 1 and stats['revisits'] and stats['rounds'] == 17


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = Random(182536)
    for test in (census, boundaries, signed):
        info = Counter()
        test(rng, info)
        print(test.__name__, ' '.join(f'{k}={info[k]}' for k in sorted(info)), flush=True)
    info = Counter()
    unshared(Random(182537), info)
    print('unshared', ' '.join(f'{k}={info[k]}' for k in sorted(info)), flush=True)
