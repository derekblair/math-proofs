"""Run with python3 -B. Reuse the graph and order bank all the way to packets.

The graph prefix is promised well formed. Check permutation recognition
separately on every bit string of the order field through four vertices.
The signed run keeps the existing test emitter, directory layout and
independent weight, cursor, heap, root, matrix and output banks.
"""
from collections import Counter
from itertools import permutations, product
from math import factorial
from random import Random
from unittest.mock import patch

import check_cut_bank_paths as paths
from check_bias_readback import adc
from check_cut_head_bank import Bank
from check_cut_pivot import depth, rank


def view(n, end, data):
    """Borrow a bank with address width fixed by the exclusive bound."""
    assert end <= len(data)
    bank = Bank(n, 0, None, end.bit_length())
    bank.bits = data
    return bank


def words(n, rows):
    return [x >> j & 1 for row in rows for x in [*row, n] for j in range(n.bit_length())]


def scan(bank, pos, fuel):
    row = []
    for _ in range(fuel):
        x, pos = bank.transfer(pos)
        bank.cost += 1
        if x is None:
            break
        row.append(x)
    return row, pos


def validate(n, order, base, bank):
    """Use the first n bits of the order field as a dirty bitmap."""
    old, cost = bank.bits[:], 0
    a, w = bank.width, bank.w

    def port(k):
        nxt, fee = adc(a, k, 1)
        assert nxt == k+1 < 1 << a
        return a+2+fee

    def decrement(left):
        z, fee = adc(w, left, (1 << w)-1)
        assert z >> w == 1
        return z-(1 << w), fee

    left = n
    while left:
        left, tick = decrement(left)
        k, offset = adc(a, base, left)
        assert k < 1 << a
        bank.bits[k] = 0
        cost += tick+offset+port(k)+2
    cost += 1
    assert bank.bits[base:base+n] == [0]*n
    left, ok, xs = n, True, iter(order)
    while left:
        x = next(xs, None)
        if x is None:
            break
        left, tick = decrement(left)
        k, offset = adc(a, base, x)
        assert k < 1 << a
        seen = bank.bits[k]
        bank.bits[k] = 1
        ok &= not seen
        cost += tick+offset+port(k)+port(k)+4
    cost += 2
    ok &= left == 0 and next(xs, None) is None
    filled = set(order[:n])
    assert bank.bits[base:base+n] == [int(v in filled) for v in range(n)]
    assert bank.bits[:base] == old[:base] and bank.bits[base+n:] == old[base+n:]
    assert cost == n*(3*a+w+4)+min(n, len(order))*(5*a+w+8)+3
    assert ok == (sorted(order) == list(range(n)))
    return ok, cost


def suffixes(rng, stats):
    for n in range(5):
        w = n.bit_length()
        base = n*w
        end = base+(n+1)*w
        prefix = words(n, [[]]*n)
        guard = [rng.randrange(2) for _ in range(7)]
        hits = 0
        for codes in product(range(1 << w), repeat=n+1):
            suffix = [x >> j & 1 for x in codes for j in range(w)]
            bank = view(n, end, prefix+suffix+guard)
            order, cursor = scan(bank, base, n+1)
            first = next((j for j, x in enumerate(codes) if x >= n), n+1)
            assert order == list(codes[:first])
            count = min(n+1, first+1)
            assert cursor == base+count*w and bank.cost == count*(bank.read+1)
            valid, charge = validate(n, order, base, bank)
            assert valid == (sorted(codes[:n]) == list(range(n)) and codes[n] >= n)
            hits += valid
            stats.update(images=1, accepted=valid, aliases=valid and codes[n] > n,
                         short=first < n, long=first > n, repeated=first == n and not valid,
                         validation=charge)
        assert hits == factorial(n)*((1 << w)-n)
    assert stats['accepted']+stats['short']+stats['long']+stats['repeated'] == stats['images']


def roundtrip(raw, order, data, stats):
    n, e = len(raw), sum(map(len, raw))
    base, end = (n+e)*n.bit_length(), (2*n+e+1)*n.bit_length()
    assert base+n <= end <= (3*(e+2*n)+2*n+1)*(2*n).bit_length()
    graph, perm = view(n, base, data), view(n, end, data)
    old = data[:]
    _, mid = graph.stage(0, raw)
    assert mid == base and data == words(n, raw)+old[base:]
    _, last = perm.stage(mid, [order])
    assert last == end and data == words(n, raw+[order])+old[end:]
    written = graph.cost+perm.cost
    assert written == (n+e)*graph.stamp+(n+1)*perm.stamp
    graph.cost = perm.cost = 0
    opened, cursor = scan(perm, base, n+1)
    assert cursor == end and perm.cost == (n+1)*(perm.read+1)
    valid, fee = validate(n, opened, base, perm)
    assert valid and opened == order
    rows, cursor = [], 0
    for _ in range(n):
        row, cursor = scan(graph, cursor, e+1)
        rows.append(row)
        graph.cost += 1
    assert cursor == base and rows == raw and data[end:] == old[end:]
    assert graph.cost == (n+e)*(graph.read+1)+n
    stats.update(images=1, exact=int(end == len(data)), repeated=int(e > sum(len(set(r)) for r in raw)),
                 empty=sum(not r for r in rows), raw_read=graph.cost, order_read=perm.cost,
                 written=written, validation=fee, bits=end)
    return rows, opened


def hosts(rng, stats):
    for n in range(4):
        edges = [(x, y) for x in range(n) for y in range(n) if x != y]
        for counts in product(range(3), repeat=len(edges)):
            raw = [[] for _ in range(n)]
            for (x, y), c in zip(edges, counts, strict=True):
                raw[x].extend([y]*c)
            for row in raw:
                rng.shuffle(row)
            end = (2*n+sum(counts)+1)*n.bit_length()
            for order in permutations(range(n)):
                data = [rng.randrange(2) for _ in range(end+stats['images']%2)]
                roundtrip(raw, list(order), data, stats)
    for n in (4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33):
        raw = [[(x+1)%n, (x+2)%n, (x+1)%n] for x in range(n)]
        data = [rng.randrange(2) for _ in range((5*n+1)*n.bit_length()+11)]
        for rows in (raw, [[] for _ in raw]):
            roundtrip(rows, rng.sample(range(n), n), data, stats)
    assert stats['exact'] and stats['repeated'] and stats['empty']


def schedule(ext, order, p, q):
    """Replay the two counters from the modular ranks of the sibling cuts."""
    widths = [1+len(set(row))+sum(x in ys for ys in ext) for x, row in enumerate(ext)]

    def visit(vs, k):
        if len(vs) <= 1:
            return 0, 0
        s, t = vs[:len(vs)//2], vs[len(vs)//2:]
        i = rank([ext[x] for x in s], t, q)
        j = rank([ext[x] for x in t], s, q)
        pairs = len(s)*i*(i+1)+len(t)*i+len(t)*j*(j+1)+len(s)*j
        masks = 2*sum(widths[x] for x in vs)*p*((k+2*i+1)+(k+2*j+1))
        a, b = visit(s, k+i)
        c, d = visit(t, k+j)
        return pairs+a+c, masks+b+d

    return visit(order, 0)


def signed(rng, stats):
    """Keep the same list of bits through input, validation, frames and packets."""
    delivery = paths.delivery
    pad, build = delivery.padded, delivery.build
    data, tree_stats = [], Counter()

    def restored(raw, order, *args):
        n, e = len(raw), sum(map(len, raw))
        size = (3*(e+2*n)+2*n+1)*(2*n).bit_length()
        assert not data
        data.extend(rng.randrange(2) for _ in range(size))
        rows, decoded = roundtrip(raw, order, data, stats)
        order[:] = decoded
        stats.update(workspace=size)
        return pad(rows, order, *args)

    class Stack(paths.Stack):
        def __init__(self, a, h):
            super().__init__(a, h)
            assert self.end <= len(data)
            self.data = data
            self.guard = data[0], data[self.end:]
            stats.update(stack=self.end, address=a)

    class Packets(Bank):
        def __init__(self, n, size, rng):
            assert stats['stack'] and size == len(data)
            super().__init__(n, 0, rng, size.bit_length())
            self.bits = data

        def check(self, *args):
            assert self.bits is data
            stats.update(batches=1)
            return super().check(*args)

    class Meter(paths.Paths):
        def edge(self, root, x, y):
            before = self.cost
            value = super().edge(root, x, y)
            stats.update(edge_fee=self.cost-before)
            return value

        def present(self, root, x):
            before = self.cost
            value = super().present(root, x)
            stats.update(mask_fee=self.cost-before)
            return value

    def measured(ext, seq, p, opened, banks, *args):
        n, e, h = len(ext), sum(map(len, ext)), depth(len(seq))
        r = max(rank([ext[x] for x in s], t) for s, t in opened)
        old, fees = tree_stats.copy(), stats.copy()
        code = build(ext, seq, p, opened, banks, *args)
        pairs = tree_stats['pairs']-old['pairs']
        masks = tree_stats['masks']-old['masks']
        binary, filters = schedule(ext, seq, p, banks.word.q)
        bound = n*h*r*(r+2)
        cap = 4*h*(n+2*e)*p*((h+1)*r+1)
        assert pairs == binary <= bound
        assert masks <= filters <= cap
        a = stats['address']
        node = a+1+max(1+a*(2*a+2), 3*a+1)
        assert stats['edge_fee']-fees['edge_fee'] <= pairs*(2*h+4)*node
        assert stats['mask_fee']-fees['mask_fee'] <= masks*(h+3)*node
        stats.update(rounds=1, pairs=pairs, masks=masks, filters=filters,
                     metered=(binary*(2*h+4)+filters*(h+3))*node,
                     reserve=(bound*(2*h+4)+cap*(h+3))*node)
        return code

    # Bypass the old graph-only staging call. The combined reader now runs
    # as the first step of padding so it can return both lists and order.
    with patch.object(paths.fixture, 'restore', lambda raw, *_: raw), \
            patch.object(delivery, 'padded', restored), patch.object(delivery, 'build', measured), \
            patch.object(paths, 'Stack', Stack), patch.object(paths, 'Paths', Meter), \
            patch.object(delivery, 'Bank', Packets):
        paths.signed(rng, tree_stats)
    assert stats['rounds'] == 17 and stats['batches'] and tree_stats['frames']
    assert stats['address'] == tree_stats['width']
    assert stats['edge_fee']+stats['mask_fee'] <= stats['metered'] <= stats['reserve']
    stats.update(frames=tree_stats['frames'])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = Random(182525)
    for test in (suffixes, hosts, signed):
        info = Counter()
        test(rng, info)
        print(test.__name__, ' '.join(f'{k}={info[k]}' for k in sorted(info)), flush=True)
