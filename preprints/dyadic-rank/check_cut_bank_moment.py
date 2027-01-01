"""Run with python3 -B. Wire the directed field builder without a dense map.

Use the graph and formula generator of check_cut_net for both traversals.
The reference recursively emits instructions. The second traversal carries
output bases and consumes the counted grid streams and other formula tokens.
The generator's four child results precede its scalar joins. Only the token
consumer, base additions and sink are metered, not production or transport.
"""
from collections import Counter
from math import factorial, prod
from random import Random
from typing import NamedTuple
from unittest.mock import patch

import check_cut_net as net
from check_archive import c
from check_bias_readback import adc
from check_cut_bank_grid import passes
from check_cut_bank_layers import ADD, COPY, END, MUL, UP, tokens
from check_cut_bank_sink import Sink, write_fee
from check_cut_build import independent_reference
from check_cut_file import File
from check_cut_layers import Layers, levels
from check_cut_number import Layout
from check_cut_records import dirty
from check_cut_source import save
from check_tiled import coefficients


class Port(NamedTuple):
    base: int
    count: int
    index: int


class Local:
    """The producer supplies a side bit and local number on every copy."""
    def __init__(self, sites):
        self.sites = sites
        self.sources = []

    def __getitem__(self, key):
        if isinstance(key, Port):
            source, i = (key.base, key.count), key.index
        else:
            source, i = (None, self.sites), key
        if source not in self.sources:
            self.sources.append(source)
        assert len(self.sources) <= 2
        return self.sources.index(source), i


class Flow(Layers):
    def __init__(self, size, q, b, tensor, stats, cost, result):
        super().__init__(size, q, b, tensor, stats)
        self.s, self.k, self.next = size, cost, 1
        self.w, self.result, self.fee = (cost+1).bit_length(), result, 0

    def put(self, op, dst, arg):
        if isinstance(arg, Port):
            # The independent program's final copy from the returned base.
            assert (op, dst, arg.count, arg.index) == (2, self.s, 1, 0)
            arg = self.s+arg.base
        super().put(op, dst, arg)

    def stage(self, sources, stream, width, exact):
        w, s, start = self.w, self.next, len(self.ops)
        assert s == 1+start and s+exact <= self.k+1
        x, mask = s, (1 << w)-1
        tags = moves = copies = sites = 0
        for tag, key in stream:
            tags += 1
            assert s <= x <= self.k+1
            if tag == END:
                assert next(stream, None) is None
                break
            assert x <= self.k
            if tag == UP:
                x, _ = adc(w, x, 0, 1)
                moves += 1
            elif tag in (ADD, MUL):
                y, _ = adc(w, x, mask)
                assert y >> w and x > s
                self.put(1 if tag == ADD else 2, self.s+(y & mask), self.s+x)
                x = y & mask
                moves += 1
            elif tag == COPY:
                side, i = key
                assert side in (0, 1)
                base, count = sources[side]
                assert 0 <= i < count
                if base is None:
                    assert count == self.s
                    src = i
                    sites += 1
                else:
                    addr, _ = adc(w, base, i)
                    assert base <= addr < base+count <= s
                    src = self.s+addr
                self.put(0, self.s+x, 1)
                self.put(2, self.s+x, src)
                copies += 1
            else:
                assert 0 <= tag < 3
                self.put(0, self.s+x, tag-1)
        else:
            raise AssertionError('missing table stop')
        assert x == s+width and width <= exact == len(self.ops)-start
        self.next, _ = adc(w, s, exact)
        assert self.next == s+exact
        assert tags <= 2*exact+1 and moves <= exact and 2*copies <= exact
        fee = 3*tags+moves*w+copies*(w+1)+w
        assert fee <= (exact+1)*(2*w+7)
        self.fee += fee
        self.ends.append(len(self.ops))
        assert self.fee <= (len(self.ops)+len(self.ends))*(2*w+7)
        two = len(sources) == 2 and all(b is not None for b, _ in sources)
        gap = two and sources[0][0]+sources[0][1] < sources[1][0]
        self.result.update(tags=tags, moves=moves, copies=copies, sites=sites,
                           two_bases=two, gaps=gap, empty=not width, stages=1)
        return s

    def table(self, formulas, width, exact):
        local = Local(self.s)
        s = self.stage(local.sources, tokens(formulas, local), width, exact)
        return [Port(s, width, i) for i in range(width)]

    def grid(self, ports, d, z, e):
        assert len(ports) == z*(d+e)
        base, count = (ports[0].base if ports else self.next), len(ports)
        assert all(x == Port(base, count, i) for i, x in enumerate(ports))
        pre = [x % self.q for row in self.pre for x in row]
        post = [x % self.q for row in self.post for x in row]
        start = len(self.ends)
        for slots, width, cost, events in passes(d, z, e, self.b, pre, post):
            assert slots == count
            stream = ((tag, (0, key) if tag == COPY else None) for tag, key in events)
            base, count = self.stage([(base, count)], stream, width, cost), width
        assert count == d*e and len(self.ends)-start == 2*levels(d)+3
        assert 2*levels(d)+4 <= 4*d*e
        self.result.update(grids=1, rank48=d > 1, empty_batches=not z)
        return [Port(base, count, i) for i in range(count)]


def records(tape):
    for op, j, a in zip(tape.ops, tape.dst, tape.src, strict=True):
        yield ('const', j, a, None) if not op else ('add' if op == 1 else 'mul', j, j, a)


def pack(n, p, flow, ref, rng, stats):
    u = Layout(n, p, flow.k)
    limit = flow.k+2+rng.randrange(16)
    bound_width = 3+3*c(u.s+limit)
    cap = (limit+1)*bound_width
    old = dirty(rng, cap+13)
    sink = Sink(u, limit, old)
    sink.drain(records(flow))
    sink.finish()
    assert sink.pos == len(ref.ops)+1
    bank = File(old[:], 0, cap.bit_length(), sink.pos, 3+3*u.a)
    save(bank, u.a, records(ref))
    assert bank.data == sink.src.data and bank.data[bank.end:] == old[bank.end:]
    bound = (limit+1)*write_fee(cap.bit_length(), limit+1, bound_width)+u.bound(limit, 0)
    assert sink.cost+flow.fee <= bound+5*limit*(2*limit.bit_length()+7)
    stats.update(banks=1, records=sink.pos, writer=sink.cost)


def check():
    rng, tensor = Random(182547), coefficients()
    stats, tests, memory = Counter(), Counter(), Counter()
    for n, p, q in ((0, 3, 3), (1, 3, 5), (2, 3, 3), (3, 3, 3), (4, 3, 5),
                    (4, 4, 3), (5, 4, 17), (8, 4, 3)):
        raw = [[y for y in range(n) if y % 4 != x % 4] for x in range(n)]
        order = list(range(n))
        if n == 5:
            raw = [[], [], [], [], []]
        elif n >= 3:
            raw[0].extend(raw[0][:2])
        if n < 8:
            rng.shuffle(order)
        ref = net.build(raw, order, p, q, tensor, tests)
        cost = len(ref.ops)-2
        with patch.object(net, 'Layers', lambda *args: Flow(*args, cost, stats)):
            live = net.build(raw, order, p, q, tensor, Counter())
        assert live.next == cost+1 and len(live.ends) <= 4*cost
        assert live.ops == ref.ops and live.dst == ref.dst and live.src == ref.src
        assert live.ends == ref.ends
        bound = 5*cost*(2*live.w+7)
        assert live.fee <= bound
        stats.update(gates=len(ref.ops), fee=live.fee, bound=bound)
        if q == 3 or n <= 1:
            pack(n, p, live, ref, rng, memory)
        for _ in range(4):
            rows = [[rng.randint(-2, 2) for _ in raw] for _ in range(p+2)]
            total, grad = independent_reference(raw, rows)
            value, got = live.run(sum(rows, []), q)
            assert value == total % q and got == [a % q for a in grad]
            stats.update(nonzero=value != 0, derivatives=len(got), values=1)
    assert tests['layers'] == stats['stages'] and tests['gates'] == stats['gates']
    assert stats['grids'] == 2*tests['moments']
    assert tests['direct'] and tests['drops'] and stats['nonzero']
    assert stats['gaps'] and stats['rank48'] and stats['empty_batches']
    for key in ('programs', 'moments', 'direct', 'drops'):
        stats[key] = tests[key]
    for name, result in (('field', stats), ('stored', memory)):
        print(name, ' '.join(f'{k}={result[k]}' for k in sorted(result)))


def signed():
    """Run the independent suffix on each collision request without unrolling it.

    Recover the full caller length from the initializer, suffix, copy and
    control lengths. Pull back derivatives through the initializer products.
    This tests the field provision, leaving physical relocation separate.
    """
    from check_cut_bank_choices import machine
    from check_cut_bank_pulses import UP, DOWN
    from check_cut_padding import padded
    from check_cut_quotient import reference

    n, p, q = 5, 3, 3
    raw = [[y for y in range(n) if x != y] for x in range(n)]
    raw[1].extend([0, 3])
    order = [4, 1, 0, 3, 2]
    rows = [[1, -1, 1, 0, 1], [-1, 1, -1, 1, 1], [1, -1, 0, 1, 1],
            [1, -1, -1, 1, 1], [-1, 1, 1, 1, -1]]
    rng, aux, stats = Random(182548), Counter(), Counter()
    ext, anchor = padded(raw, order, p, aux)
    seq = order+[n+x for x in order]
    tensor = coefficients()
    ref = net.build(ext, seq, p, q, tensor, aux)
    cost = len(ref.ops)-2
    with patch.object(net, 'Layers', lambda *args: Flow(*args, cost, stats)):
        live = net.build(ext, seq, p, q, tensor, Counter())
    assert live.next == cost+1 and live.ends == ref.ends
    assert (live.ops, live.dst, live.src) == (ref.ops, ref.dst, ref.src)
    size = n*(p+2)
    footprint = 2*size+(cost+1)+len(live.ops)+2
    length = 0

    def invoke(space, k):
        nonlocal length
        groups = [[0], [1]]
        for i in range(k):
            groups.append([2+t for t in space.postfix(i) if t != '*'])
        assert sorted(sum(groups, [])) == list(range(p+2))
        inputs = []
        for group in groups:
            inputs += [prod(rows[i][x] for i in group) for x in range(n)]+[0]*n
        inputs += [int(x == anchor) for x in range(2*n)]*(p-k)
        z, grad = live.run(inputs, q)
        pull = [0]*size
        for j, group in enumerate(groups):
            for i in group:
                for x in range(n):
                    other = prod(rows[t][x] for t in group if t != i)
                    pull[n*i+x] = grad[2*n*j+x]*other % q
        length += footprint+n*(2+3*p-2*k)
        yield 'value', [z]+pull

    # A scalar plus its whole gradient per slot. The only control
    # multiplication is negation by a freshly written constant.
    slots, offset = {}, 0
    for event in machine(p, 0, rng, aux, invoke, 1):
        if event in (UP, DOWN):
            offset += 1 if event == UP else -1
            assert offset >= 0
        elif event[0] == 'value':
            slots[offset] = event[1]
        else:
            length += 1
            op, j, x, y = event
            if op == 'const':
                slots[offset+j] = [x]+[0]*size
            elif op == 'add':
                slots[offset+j] = [a+b for a, b in zip(slots[offset+x], slots[offset+y], strict=True)]
            else:
                assert op == 'mul' and slots[offset+y] == [-1]+[0]*size
                slots[offset+j] = [-a for a in slots[offset+x]]
    assert offset == 0 and aux['calls'] == factorial(p)
    value, *grad = [a % q for a in slots[0]]
    total, want, pins = reference(raw, rows, aux)
    assert value == total % q != 0 and grad == [g % q for g in want]
    assert [a*b % q for a, b in zip(sum(rows, []), grad, strict=True)] == [v % q for v in pins]
    assert length == 29856343
    share = length//factorial(p)
    assert footprint <= share
    rate = 2*share.bit_length()+7
    reserve = 5*share*rate
    assert live.fee <= reserve and factorial(p)*reserve <= 5*length*rate
    print('signed', f'callee={len(live.ops)} calls={aux["calls"]} length={length}',
          f'footprint={footprint} share={share} fee={live.fee} reserve={reserve}',
          f'total={total} mod3={value} derivatives={len(grad)} pins={len(pins)}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
    signed()
