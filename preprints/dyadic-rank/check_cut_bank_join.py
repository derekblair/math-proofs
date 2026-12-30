"""Run with python3 -B. Connect the four bank models on a directed example.

One endpoint pair is evaluated as a two-coordinate moment product. The
other pairs use their direct two-step lists. This fixture supplies the
split, factors and normalized tensor. It tests the interface through
signed playback and does not budget the whole graph compiler.
"""
from collections import Counter
from itertools import permutations
from random import Random
from types import SimpleNamespace
from unittest.mock import patch

import check_cut_bank_layers as maps
from check_cut_bank_grid import passes
from check_cut_bank_linked import check as read
from check_cut_bank_pulses import dispatch, pulse
from check_cut_build import Tape
from check_cut_layers import Layers, moments, coordinate, leaf
from check_cut_link import link
from check_cut_number import Layout
from check_cut_padding import padded
from check_cut_quotient import reference
from check_cut_synth import gather, mul


def operands(events, keys):
    """Route the producer's flat numbers to the existing map interface."""
    for tag, key in events:
        if tag == 3:
            assert 0 <= key < len(keys)
            yield tag, keys[key]
        else:
            assert key is None
            yield tag, None


class CounterGrid(maps.Stream):
    def grid(self, ports, d, z, e):
        assert list(ports) == list(range(d*z+z*e))
        pre = [x % self.q for row in self.pre for x in row]
        post = [x % self.q for row in self.post for x in row]
        # The surrounding shore and dot tables still use the usual formulas.
        # Inside the grid pass the counter's events directly to the consumer.
        with patch.object(maps, 'tokens', operands):
            for slots, width, cost, events in passes(d, z, e, self.b, pre, post):
                assert slots == len(self.current)
                ports = self.table(events, width, cost)
        assert self.line is None and len(ports) == d*e
        return ports


def independent(host, anchor, p, q, rng, stats):
    m, b, tensor = len(host), q.bit_length(), maps.tensor()
    s, code = (p+2)*m, Tape()
    code.put(0, s, 0)
    for x, y in permutations(range(m), 2):
        zs = sorted(a for a in set(host[x]) if y in host[a])
        if not zs or (x, y) == (0, 1):
            continue
        f = mul(leaf(x), leaf(m+y))
        for i in range(p):
            f = mul(f, gather([leaf((2+i)*m+a) for a in zs]))
        code.emit(f, s+1)
        code.put(1, s, s+1)
        stats['direct'] += 1

    # Separate the padding anchor and all original middles for (0,1).
    zs = sorted(a for a in set(host[0]) if 1 in host[a])
    assert zs == [2, 3, 4, anchor]
    zero, one = s+1, s+2
    code.put(0, zero, 0)
    code.put(0, one, 1)
    names = [0, zero, zero, m+1]+[zero]*(2*p+8*p)
    for i in range(p):
        pos = (2+i)*m
        code.emit(gather([leaf(pos+a) for a in zs[:-1]]), s+3+i)
        for j, lhs in enumerate((pos+anchor, s+3+i)):
            names[coordinate(False, 0, i, j, 2, p, 2)] = lhs
            names[coordinate(True, 1, i, j, 2, p, 2)] = one

    ref = Layers(len(names), q, b, tensor, Counter())
    ref.base = s+3+p
    out = moments(ref, 1, 1, p, 2, names)
    live = CounterGrid(ref, m, p, names, maps.pair(1, 1, p, 2), rng, stats)
    moments(live, 1, 1, p, 2)
    live.compare(ref, out)
    assert stats['shared_passes'] == 10 and stats['connections'] > 0
    for op, j, arg in zip(live.ops, live.dst, live.src, strict=True):
        code.put(op, j, arg)
    code.put(1, s, out[0])
    stats['independent'] = len(code.ops)
    return code


def caller(n, p, anchor, src, rng, stats):
    """Relocate a single suffix, then feed six private initializations."""
    base = (p+2)*n
    local = Layout(2*n, p, max(src.dst)-2*base)
    suffix, _ = link(local, src, stats)

    def group(t, x):
        if isinstance(t, int):
            return leaf((2+t)*n+x)
        return mul(group(t[0], x), group(t[1], x))

    def invoke(done):
        init = Tape()
        for i in range(2*base):
            role, x = divmod(i, 2*n)
            if role >= len(done)+2:
                f = 'const', int(x == anchor)
            elif x >= n:
                f = 'const', 0
            else:
                f = leaf(role*n+x) if role < 2 else group(done[role-2], x)
            init.emit(f, base+1+i)
        for op, j, x in zip(init.ops, init.dst, init.src, strict=True):
            assert op != 1
            yield ('mul', j, j, x) if op else ('const', j, x, None)
        for i in range(2*base, local.size):
            yield 'const', base+1+i, 0, None
        for op, j, x in suffix:
            if op:
                yield ('add' if op == 1 else 'mul'), base+j, base+j, base+x
            else:
                yield 'const', base+j, x, None

    dst = Tape()

    def send(op, j, x, y):
        assert op == 'const' or j == x
        dst.put({'const': 0, 'add': 1, 'mul': 2}[op], j, x if op == 'const' else y)

    # Bound the private local width and the total event count separately.
    size = 2*local.size+3*2**p
    limit = size+len(suffix)+n*(2+3*p)
    for i in range(p):
        size = (i+1)*size+2
        limit = (i+1)*limit+i+4
    layout = SimpleNamespace(k=size-1, s=base)
    pulse(dispatch(p, base, rng, stats, invoke), layout, send, stats, limit)
    assert stats['calls'] == 6 and max(dst.dst) < base+size
    return dst


def check():
    rng, n, p, q = Random(182546), 5, 3, 3
    source, field, control, values = (Counter() for _ in range(4))
    raw, order = [[3, 2, 4, 2], [], [1], [1, 1], [1]], [4, 2, 0, 3, 1]
    rows, order2 = read(raw, order, [1]*128, rng, source, True, True)
    assert source['revisits'] and source['repeats']
    host, anchor = padded(rows, order2, p, source)
    code = independent(host, anchor, p, q, rng, field)
    tape = caller(n, p, anchor, code, rng, control)
    totals = []
    for _ in range(8):
        weights = [[rng.randrange(-2, 3) for _ in raw] for _ in range(p+2)]
        target, grad, pins = reference(raw, weights, values)
        inputs = sum(weights, [])
        value, adj = tape.run(inputs, q)
        assert value == target % q and adj == [x % q for x in grad]
        assert [x*y % q for x, y in zip(inputs, adj, strict=True)] == [z % q for z in pins]
        values.update(nonzero=bool(value), partials=len(adj),
                      zero_input=sum(x == 0 and y != 0 for x, y in zip(inputs, adj, strict=True)))
        totals.append(target)
    assert values['nonzero'] and values['negative'] and values['zero_input']
    for label, counts in [('linked', source), ('field', field), ('collision', control),
                          ('signed', values)]:
        print(label, ' '.join(f'{k}={counts[k]}' for k in sorted(counts)))
    print('totals', totals)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
