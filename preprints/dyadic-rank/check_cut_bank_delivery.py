"""Run with python3 -B. Addressed strips to shuffled signed queries.

Use the screened width for scan words and the per-prime width for numeral
formulas. To keep the rank-drop example small, share equal arithmetic
subexpressions within each independent program. This tests values and
selected component charges.
"""
from collections import Counter
from random import Random
from unittest.mock import patch

import check_cut_bank_scan as packed
import check_cut_net as net
from check_bias_readback import adc, locate
from check_cut_bank_rounds import postorder
from check_cut_build import numeral, strip
from check_cut_dispatch import deliver
from check_cut_head_bank import Bank
from check_cut_head_control import choose
from check_cut_odd import screen
from check_cut_padding import leaves, padded, wrap
from check_cut_panel_words import fetch, route
from check_cut_pivot import depth
from check_cut_quotient import reference
from check_cut_stream import checked
from check_cut_traffic import bank, guards, load, pack
from check_cut_word_pivot import Words, replay
from check_tiled import coefficients


class Shared(net.Layers):
    """Keep numbered gates, folding zero and one in the padded grids."""

    def __init__(self, *args):
        super().__init__(*args)
        self.index = {}

    def mix(self, weights, ports):
        zero = self.index.get(net.ZERO)
        return net.gather([net.mul(self.digits[c % self.q], net.leaf(j))
                           for c, j in zip(weights, ports, strict=True)
                           if c % self.q and j != zero])

    def node(self, f):
        op, x, *tail = f
        if op == 'leaf':
            return x
        if op == 'const':
            assert x in (0, 1)
            key = f
        else:
            a, b = self.node(x), self.node(tail[0])
            zero, one = self.index.get(net.ZERO), self.index.get(net.ONE)
            if op == 'add':
                if zero in (a, b):
                    return b if a == zero else a
            else:
                assert op == 'mul'
                if zero in (a, b):
                    return zero
                if one in (a, b):
                    return b if a == one else a
            key = op, a, b
        if key not in self.index:
            j = self.base+len(self.index)
            if op == 'const':
                self.put(0, j, x)
            else:
                assert a < j and b < j
                self.put(0, j, 1)
                self.put(2, j, a)
                self.put(1 if op == 'add' else 2, j, b)
            self.index[key] = j
        return self.index[key]

    def table(self, formulas, width, exact):
        start = len(self.ops)
        ports = [self.node(f) for f in formulas]
        assert len(ports) == width
        self.stats['gates'] += len(self.ops)-start
        return ports


def packets(heads, names, events, stats):
    """Overwrite the support rows. Reread a hit name until its candidate."""
    if not names:
        assert not events
        return []
    n, h = heads.n, depth(heads.n)
    old, start, cursor, flags = heads.bits[:], heads.cost, 0, 0
    for key, hits in events:
        cursor = heads.transfer(cursor, key)
        active = set(hits)
        for i, name in enumerate(names):
            flags += 1
            if i in active:
                cursor = heads.transfer(cursor, name)
        cursor = heads.transfer(cursor, n)
    end = heads.transfer(cursor, n)
    words = 1+sum(2+len(hits) for _, hits in events)
    assert words <= 3*sum(len(hits) for _, hits in events)+1
    assert end == words*heads.w and old[end:] == heads.bits[end:]
    image = heads.bits[:]
    cursor = columns = comparisons = 0
    result = []
    for _ in range(n+1):
        key, cursor = heads.transfer(cursor)
        if key is None:
            break
        hits = []
        for i, name in enumerate(names):
            x, nxt = heads.transfer(cursor)
            columns += 1
            if x is not None:
                a, left = adc(h, name, (1 << h)-1-x, 1)
                b, right = adc(h, x, (1 << h)-1-name, 1)
                columns += left+right
                comparisons += 1
                if a >> h and b >> h:
                    hits.append(i)
                    cursor = nxt
        stop, cursor = heads.transfer(cursor)
        assert stop is None
        result.append((key, hits))
    assert image == heads.bits and cursor == end and result == events
    polls = len(names)*len(events)
    assert flags == polls and columns == polls+2*h*comparisons
    assert heads.cost-start == words*heads.stamp+(2*len(events)+1+polls)*heads.read
    price = heads.cost-start+flags+columns
    unit = 3*heads.stamp+1+(heads.read+2*h+1)+2*heads.read
    bound = (len(events)+1)*len(names)*unit
    assert price <= bound
    stats.update(packet_words=words, polls=polls, packet_price=price, packet_bound=bound)
    return result


def pull(directory, s, t, n, banks, stats):
    """Open rows at a merge. During interpolation fetch only requested bits."""
    h, opens, probes = depth(n), 0, 0

    def batch(ids):
        nonlocal opens
        assert len(ids) <= banks.limit and ids == sorted(set(ids))
        opens += len(ids)
        banks.names = ids
        return banks.batch(n, [fetch(directory, x, h)[0] for x in ids])

    def merge(ids, d):
        if d:
            m = len(ids)//2
            ids = merge(ids[:m], d-1)+merge(ids[m:], d-1)
        return sorted(ids[i] for i, _, _ in batch(ids))

    class Row:
        def __init__(self, x):
            self.x = x

        def __contains__(self, y):
            nonlocal probes
            probes += 1
            return fetch(fetch(directory, self.x, h)[1], y, h) is not None

    names = merge(sorted(s), depth(len(s)))
    basis = [Row(x) for x in names]
    tape = batch(names)
    k = len(names)
    assert len(tape) == k
    coeff = {x: replay(Row(x), basis, tape, banks.word) for x in s}
    terms = [({x: coeff[x][i] for x in s}, {y: int(y in row) for y in t})
             for i, row in enumerate(basis)]
    assert probes == len(s)*k*(k+1)+len(t)*k
    stats.update(opens=opens, probes=probes, nodes=(opens+2*probes)*(h+1))
    return terms


def relay(banks, n, s, t, terms, stats):
    """Each term overwrites the start of the matrix bank after the final scan."""
    b, mem = banks.word.b, banks.mat
    tags = [(i, x) for i, side in enumerate((s, t)) for x in side]
    width = (n*b).bit_length()
    cost, values = 0, []
    for term in terms:
        old = mem[:]
        decoded = {}, {}
        for read in (False, True):
            cur = 0
            for i, x in tags:
                word = 0
                for j in range(b):
                    if read:
                        word |= mem[cur+j] << j
                    else:
                        mem[cur+j] = term[i][x] >> j & 1
                    cost += 2*width+1
                if read:
                    decoded[i][x] = word
                cur, fee = adc(width, cur, b)
                cost += fee
                assert cur < 1 << width
            assert mem[cur:] == old[cur:]
        assert decoded == term
        values.append(decoded)
    count = len(tags)*len(values)
    assert cost == 2*count*(b*(2*width+1)+width)
    stats.update(terms=len(values), words=count, relay=cost)
    return values


def build(ext, order, p, tables, banks, tensor, stats):
    """Supply both strips before descending. Check the emitted moment calls."""
    n, h, q = len(ext), depth(len(ext)), banks.word.q
    bound = (h+1)*n+1
    decisions, gates = Counter(), Counter()
    expected, observed = {}, []
    spans = {tuple(order): 0}
    cuts = iter(tables)

    def tally(xs):
        c = 0
        for _ in xs:
            c, fee = adc(n.bit_length(), c, 0, 1)
            stats['tally'] += fee
        assert c == len(xs) <= n
        return c

    def supply(adj, s, t, prime, width, counters):
        assert prime == q and counters is gates
        key = tuple(s), tuple(t)
        assert next(cuts) == key
        k = spans[tuple(s+t)] if tuple(s+t) in spans else spans[tuple(t+s)]
        terms = pull(tables[key], s, t, n, banks, stats)
        terms = relay(banks, n, s, t, terms, stats)
        cols = [({x: numeral(width, l[x]) for x in s},
                 {y: numeral(width, u[y]) for y in t}) for l, u in terms]
        rational, reference_cols = strip(adj, s, t, q, width, Counter())
        assert cols == reference_cols
        m, u, i = tally(s), tally(t), tally(cols)
        child, direct = choose(n, p, bound, m, u, k, i, decisions)
        spans[tuple(s)] = child
        expected[key] = m, u, k+2*i+1, direct
        stats['drops'] += len(cols) < rational
        return rational, cols

    moments = net.moments

    def record(tape, left, right, arity, span, wires):
        assert arity == p
        observed.append((left, right, span))
        return moments(tape, left, right, arity, span, wires)

    with patch.object(net, 'strip', supply), patch.object(net, 'moments', record), \
            patch.object(net, 'Layers', Shared):
        program = net.build(ext, order, p, q, tensor, gates)
    assert next(cuts, None) is None and gates['gates'] == len(program.ops)
    assert gates['direct'] == decisions['direct'] and gates['moments'] == decisions['moments']
    emitted = [expected[tuple(s), tuple(t)] for s, t in postorder(order, h)]
    assert observed == [(a, b, r) for a, b, r, direct in emitted if not direct]
    # The original eight-vertex host is the first child of the padded root.
    assert list(expected.values())[2:4] == [(4, 4, 8, False) if q == 3 else (4, 4, 10, True)]*2
    stats.update(decisions)
    stats.update(programs=1, independent=len(program.ops))
    return program


def main():
    rng, stats = Random(182103), Counter()
    n, p = 8, 3
    raw = [[j for j in reversed(range(n)) if j % 4 != i % 4 and (i, j) != (0, 1)]
           for i in range(n)]
    for row in raw:
        row.extend(row[:2])
    order = [7, 6, 5, 4, 0, 1, 2, 3]
    rows = [[-1, -1, 0, -1, 0, -1, -1, -1], [1, -1, 1, -1, -1, -1, 0, -1],
            [0, 0, -1, 0, -1, 1, 1, -1], [-1, -1, 1, 1, -1, 0, 1, 1],
            [-1, 1, 1, 1, 1, 1, -1, 1]]
    ext, anchor = padded(raw, order, p, Counter())
    seq = order+[n+x for x in order]
    assert anchor == n
    tables = route(ext, seq, Counter())
    total, grad, pins = reference(raw, rows, stats)
    assert total < 0 and min(pins) < 0 < max(pins)
    assert any(not x and g for x, g in zip(sum(rows, []), grad, strict=True))
    radius = n**(2+p)
    qs, b, _ = screen(depth(2*radius+1))
    heads = Bank(2*n, (2*n+1+3*sum(map(len, ext)))*(2*n).bit_length(), rng)
    banks = packed.Coupled(qs[0], b, 0, 0, 2*4, 7, Counter())
    assert len(banks.mat) == max(4*4**2*b, 2*n*b)+7
    traffic = Counter()

    def addressed(size, rows, ledger):
        assert size == heads.n
        events = heads.check(0, rows, traffic)
        assert events == list(checked(size, rows, ledger))
        return packets(heads, banks.names, events, stats)

    tensor = coefficients()
    calls = list(leaves([(2,), (3,), (4,)]))
    s, wide = len(pins), b*len(qs)+1
    weights, _ = pack(rows, 1, 3, rng)
    image = weights.data[:]
    slots = bank(7, s, wide, rng)
    before = slots.data[:]
    slots.seed([0]*s)
    modulus = 1
    keys = [locate(i, n, p)[0] for i in range(s)]
    for q in reversed(qs):
        banks.word = Words(q, b)
        with patch.object(packed, 'checked', addressed):
            code = build(ext, seq, p, tables, banks, tensor, stats)
        caller = wrap(n, p, anchor, code, calls)
        inputs = [load(weights, key, n, p, b, q)[0] for key in keys]
        value, adj = caller.run(inputs, q)
        assert value == total % q and adj == [g % q for g in grad]
        inv = pow(modulus, -1, q)
        for i, key in enumerate(keys):
            x, _ = load(weights, key, n, p, b, q)
            z = x*adj[i] % q
            assert z == pins[i] % q
            old = slots.read(i)
            slots.put(i, old+modulus*((z+radius-old)*inv % q))
        modulus *= q
        assert slots.view() == [(z+radius) % modulus for z in pins]
        guards(slots, before)
        stats.update(calls=len(calls), caller=len(caller.ops), updates=s)
    assert modulus > 2*radius and weights.data == image and weights.reads == len(qs)*2*s
    assert traffic['batches'] == banks.stats['batches']
    assert stats['tests'] == len(tables)*len(qs) and stats['drops'] == 2
    deliver([slots.read(i) for i in range(s)], pins, n, p, radius, wide, 9, rng, stats)
    stats.update(total=total, batches=traffic['batches'], packets=traffic['packets'],
                 reloads=banks.stats['reloads'], panels=len(tables), input_reads=weights.reads)
    print(' '.join(f'{k}={stats[k]}' for k in sorted(stats)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
