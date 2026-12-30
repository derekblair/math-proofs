"""Join the compact input, reserved workspace, controller and field wiring.

The eight intervals in this experiment are for the controller and scalar
data. The compiler, relocated Tape and evaluator use separate host storage.
Addresses inside Tape use ordinary checked integer arithmetic.
"""
from collections import Counter
from random import Random
from unittest.mock import patch

import check_cut_bank_choices as choices
from check_bias_readback import adc
from check_cut_bank_edges import exercise, layout
from check_cut_bank_moment import Flow, coefficients, net
from check_cut_bank_reserve import absolute, install
from check_cut_build import Tape
from check_cut_padding import padded
from check_cut_quotient import reference
from check_cut_records import dirty


def check():
    n, p, q = 5, 3, 3
    s = (p+2)*n
    rng, stats, aux = Random(182557), Counter(), Counter()
    raw = [[y for y in range(n) if y != x] for x in range(n)]
    raw[1].extend([0, 3])
    order = [4, 1, 0, 3, 2]
    records = [(x, y) for x, row in enumerate(raw) for y in row]
    data = dirty(rng, layout(n, len(records))[2])
    for i, x in enumerate(order):
        records.insert(3*i, (n, x))
    decoded, seq = exercise(n, records, data, stats)
    assert (decoded, seq) == (raw, order)

    v, u = p.bit_length(), 2*p-2
    w = u.bit_length()
    widths = [p*v, 2*p*w, u*w, 3*s, 2*s, 2*s, 2*s, 2]
    edge_image = bytes(data)
    short, _, why = install(data, len(data)-sum(widths)+1, widths)
    assert short is None and why == 'short' and data == edge_image
    spans, fee, why = install(data, 0, widths)
    assert why == 'ok' and not any(data[:sum(widths)])
    stats.update(clear=fee, spans=len(spans), reused=sum(widths))

    def transfer(bank, i, width, value=None):
        if value is not None:
            assert 0 <= value < 1 << width
        result, charge = absolute(data, spans, bank, i*width, width, value)
        stats.update(access=charge, transfers=1)
        return result

    class Packed(choices.Workspace):
        def __init__(self, count, unused):
            assert count == p
            self.p, self.v, self.links, self.w = p, v, u, w
            self.base, self.end, self.data = 0, sum(widths[:3]), data
            self.guard = data[:0], data[self.end:]
            self.accesses = self.digits = self.bits = self.merges = 0
            self.next_accesses = 0

        def digit(self, i, value=None):
            self.digits += 1
            self.bits += v
            return transfer(0, i, v, value)

        def field(self, i, value=None):
            self.accesses += 1
            self.next_accesses += i >= 2*p
            self.bits += w
            return transfer(1, i, w, value) if i < 2*p else transfer(2, i-2*p, w, value)

    ext, anchor = padded(decoded, seq, p, aux)
    with patch.object(net, 'Layers', lambda *args: Flow(*args, 2487981-2, aux)):
        live = net.build(ext, seq+[n+x for x in seq], p, q, coefficients(), aux)
    assert len(live.ops) == live.next+1 == 2487981
    size = 2*s+live.next
    out = Tape()

    def invoke(space, k):
        for i in range(2*s):
            role, x = divmod(i, 2*n)
            j = s+1+i
            if role >= k+2:
                yield 'const', j, int(x == anchor), None
            elif x >= n:
                yield 'const', j, 0, None
            elif role < 2:
                yield 'const', j, 1, None
                yield 'mul', j, j, n*role+x
            else:
                yield from space.emit(role-2, n, x, j)
        yield 'suffix',

    offset = 0
    with patch.object(choices, 'Workspace', Packed):
        for event in choices.machine(p, s, rng, stats, invoke, n):
            if event in (choices.UP, choices.DOWN):
                a = p.bit_length()+1
                up = event == choices.UP
                step, _ = adc(a, offset, 1 if up else (1 << a)-1)
                assert step >> a == int(not up)
                offset = step % (1 << a)
            elif event == ('suffix',):
                base = s+offset+1
                for i in range(2*s, size):
                    out.put(0, base+i, 0)
                for op, j, x in zip(live.ops, live.dst, live.src, strict=True):
                    assert 2*s <= j < size and (not op or 0 <= x < size)
                    out.put(op, base+j, base+x if op else x)
                out.put(0, s+offset, 1)
                out.put(2, s+offset, base+2*s)
            else:
                op, j, x, y = event
                assert j >= s and (op == 'const' or x == j)
                src = x if op == 'const' else y+offset if y >= s else y
                out.put({'const': 0, 'add': 1, 'mul': 2}[op], j+offset, src)
    length = len(out.ops)
    assert not offset and length == 29856343 and stats['calls'] == 6
    a, h = len(data).bit_length(), len(spans).bit_length()
    def rate(i, width):
        return (i+1)*(h+2)+(width+1)*(2*a+1)

    _, _, digits, endpoints, links = choices.counts(p, n)
    assert stats['access'] == digits*rate(0, v)+endpoints*rate(1, w)+links*rate(2, w)
    stats['controller'] = stats['access']
    share = length//stats['calls']
    assert size+len(live.ops)+2 <= share
    assert live.fee <= 5*share*(2*share.bit_length()+7)
    stats.update(callee=len(live.ops), wiring=live.fee, length=length, share=share)

    rows = [[1, -1, 1, 0, 1], [-1, 1, -1, 1, 1], [1, -1, 0, 1, 1],
            [1, -1, -1, 1, 1], [-1, 1, 1, 1, -1]]
    totals = []
    for sample in (rows, [[rng.randrange(-2, 3) for _ in range(n)] for _ in rows],
                   [[0]*n]+rows[1:]):
        total, grad, pins = reference(raw, sample, aux)
        totals.append(total)
        for i, x in enumerate(sum(sample, [])):
            transfer(3, i, 3, x+3)
            transfer(4, i, 2, (transfer(3, i, 3)-3) % q)
        z, adj = out.run([transfer(4, i, 2) for i in range(s)], q)
        transfer(7, 0, 2, z)
        assert transfer(7, 0, 2) == total % q
        for i, g in enumerate(adj):
            transfer(5, i, 2, g)
            assert transfer(5, i, 2) == grad[i] % q
            transfer(6, i, 2, transfer(5, i, 2)*transfer(4, i, 2) % q)
            assert transfer(6, i, 2) == pins[i] % q
        stats.update(derivatives=len(adj), pins=len(pins), runs=1)
    assert totals[0] == -10 and totals[-1] == 0
    assert data[sum(widths):] == edge_image[sum(widths):]
    print('reuse', *(f'{k}={stats[k]}' for k in sorted(stats)))
    print('totals', totals)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
