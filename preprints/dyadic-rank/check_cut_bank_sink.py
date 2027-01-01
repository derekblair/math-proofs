"""Run with python3 -B. Issue gates without an advance count, then replay.

Compare an addressed capacity writer with the exact-length encoder and
compare the resulting sweeps with a forward Jacobian. Price source labels,
writes and reads. Formula construction, input maps and Python control are
outside these counts. Formula tests use small composed tables.
"""
from collections import Counter
from itertools import product
from random import Random

from check_archive import c
from check_bias_readback import adc
from check_cut_build import Tape
from check_cut_file import File, port
from check_cut_net import length
from check_cut_number import Layout
from check_cut_records import Slice, dirty, lower, rise, tangent
from check_cut_source import save, scan
from check_cut_synth import alphabet


def unit(A, t, w):
    h = t.bit_length()
    return h+port(A, t, w)+(h+w+1)+3


def write_fee(A, t, w):
    return unit(A, t, w)+t.bit_length()+2


class Sink:
    def __init__(self, u, limit, old):
        self.u, self.pos, self.cost = u, 0, 0
        self.h = (limit+1).bit_length()
        self.src = File(old[:], 0, ((limit+1)*(3+3*c(u.s+limit))).bit_length(),
                        limit+1, 3+3*u.a)

    def push(self, word):
        t, h = self.src.size, self.h
        test, guard = adc(h, self.pos, (1 << h)-1-t, 1)
        assert test < 1 << h
        before = self.src.price()
        self.src.put(self.pos, word)
        self.pos, inc = adc(h, self.pos, 1)
        assert self.pos <= t
        self.cost += guard+self.src.price()-before+(h+self.src.b+1)+3+inc+2

    def field(self, name):
        value, cost = self.u.label(name)
        self.cost += cost
        return value

    def send(self, op, j, x, y=None):
        dst = self.field(j)
        if op == 'const':
            tag, left, right = {0: 0, 1: 1, -1: 2}[x], dst, dst
        else:
            tag = {'add': 3, 'mul': 4}[op]
            left, right = self.field(x), self.field(y)
        base = self.u.base
        self.push(right+base*(left+base*(dst+base*tag)))

    def drain(self, chunk):
        names = self.u.names
        for op, j, x, y in chunk:
            if op == 'const':
                self.send(op, names[j], x)
            else:
                self.send(op, names[j], names[x], names[y])

    def finish(self):
        self.push(5*self.u.base**3)

    def same(self, other):
        assert self.pos == other.pos and self.cost == other.cost
        assert self.src.data == other.src.data

    def write(self, f, s, inputs):
        """Send each gate directly. The right subtree can reuse future slots."""
        op, x, *rest = f
        dest = ('scratch', s)
        if op == 'const':
            self.send(op, dest, x)
        elif op == 'leaf':
            self.send('const', dest, 1)
            self.send('mul', dest, dest, inputs[x])
        else:
            self.write(x, s, inputs)
            self.write(rest[0], s+1, inputs)
            self.send(op, dest, dest, ('scratch', s+1))

    def table(self, rows, inputs):
        s = 1+self.pos
        for i, f in enumerate(rows):
            self.write(f, s+i, inputs)
        return [('scratch', s+i) for i in range(len(rows))]


def replay(src, u, code, q, rng, stats):
    m, a, b = src.size, u.a, (q-1).bit_length()
    end = m*(2+3*a+2*b)
    frames = Slice(dirty(rng, end+13), 0, end.bit_length(), m, a, b)
    guard = frames.data[end:]
    _, read = scan(src, frames, q)
    assert read == m*unit(src.A, m, src.b)
    inputs = [rng.randrange(q) for _ in u.names]
    values = inputs[:]
    adj = [int(j == u.s) for j in range(u.size)]
    pos, _ = rise(frames, q, values, 0, m)
    lower(frames, q, adj, pos, m+1)
    assert pos+1 == m and frames.data[end:] == guard
    assert (values, adj) == tangent(code, q, inputs, u.s)
    stats.update(playbacks=1, read=read)


def check(u, code, pad, rng, stats, tables=None):
    limit = max(u.k+1, len(code))+pad
    cap = (limit+1)*(3+3*c(u.s+limit))
    old = dirty(rng, cap+11)
    whole = Sink(u, limit, old)
    whole.drain(iter(code))
    for split in (range(len(code)+1) if len(code) <= 2 else (rng.randrange(len(code)+1),)):
        parts = Sink(u, limit, old)
        parts.drain(iter(code[:split]))
        assert parts.pos == split and parts.src.data[split*parts.src.b:] == old[split*parts.src.b:]
        parts.drain(iter(code[split:]))
        parts.same(whole)
        stats['splits'] += 1
    whole.finish()
    if tables is not None:
        direct = Sink(u, limit, old)
        inputs = u.names[:u.s]
        left, right, mixed, final = tables
        both = direct.table(left, inputs)+direct.table(right, inputs)
        bound = direct.table(mixed, inputs+both)
        out, = direct.table(final, bound)
        assert direct.pos == u.k
        answer = ('scratch', 0)
        direct.send('const', answer, 1)
        direct.send('mul', answer, answer, out)
        direct.finish()
        direct.same(whole)
        stats.update(tables=4, formulas=sum(map(len, tables)))

    m, A, w = whole.pos, cap.bit_length(), whole.src.b
    assert m == len(code)+1 == whole.src.writes and whole.src.reads == 0
    exact = File(old[:], 0, A, m, w)
    assert save(exact, u.a, code) == m*write_fee(A, m, w)
    assert exact.data == whole.src.data and exact.data[m*w:] == old[m*w:]
    assert exact.view()[-1] == 5 << (3*u.a)
    labels = sum(1 if op == 'const' else 3 for op, *_ in code)
    price = m*write_fee(A, limit+1, w)+labels*(u.address+u.a+1)
    bound = (limit+1)*write_fee(A, limit+1, 3+3*c(u.s+limit))+u.bound(limit, 0)
    assert whole.cost == price <= bound
    src = File(whole.src.data, 0, A, whole.pos, w)
    for q in (2, 17):
        replay(src, u, code, q, rng, stats)
    assert src.reads == 2*m and src.data == exact.data
    stats.update(runs=1, empty=m == 1, full=m == limit+1, records=m, labels=labels,
                 wider=whole.h > m.bit_length(), zero_width=u.a == 0,
                 saved_labels=3*len(code)-labels, fee=price, allowance=bound)


def census(rng, stats):
    for n, p, k in ((0, 0, 0), (0, 0, 1), (1, 0, 0)):
        u = Layout(n, p, k)
        for size in range(3):
            for code in product(alphabet(u.s, k), repeat=size):
                for pad in (0, 7):
                    check(u, code, pad, rng, stats)
                stats['programs'] += 1
    assert stats['programs'] == 4571


def boundaries(rng, stats):
    for k, size in product((0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32),
                           (0, 1, 2, 3, 6, 7, 8, 14, 15, 16, 30, 31, 32, 62, 63, 64)):
        u = Layout(rng.randrange(8), rng.randrange(6), k)
        code = []
        for _ in range(size):
            op = rng.choice(('const', 'add', 'mul'))
            args = (rng.randrange(-1, 2), None) if op == 'const' else rng.choices(range(u.size), k=2)
            code.append((op, rng.randrange(u.size), *args))
        check(u, code, rng.choice((0, 1, 15, 128)), rng, stats)


def formulas(rng, stats):
    def expression(count, depth):
        if depth and rng.randrange(3):
            return (rng.choice(('add', 'mul')), expression(count, depth-1),
                    expression(count, depth-1))
        if count and rng.randrange(3):
            return 'leaf', rng.randrange(count)
        return 'const', rng.randrange(-1, 2)

    def map_inputs(f, inputs):
        op, x, *tail = f
        if op == 'const':
            return f
        if op == 'leaf':
            return op, inputs[x]
        return op, map_inputs(x, inputs), map_inputs(tail[0], inputs)

    for _ in range(80):
        n, p = rng.randrange(5), rng.randrange(6)
        s = n*(p+2)
        left, right = [[expression(s, 2) for _ in range(rng.randrange(1, 4))] for _ in range(2)]
        mixed = [expression(s+len(left)+len(right), 3) for _ in range(rng.randrange(1, 4))]
        final = [('mul', ('leaf', 0), expression(len(mixed), 3))]
        tables = left, right, mixed, final
        k = sum(length(f) for table in tables for f in table)
        ref = Tape()

        def block(rows, inputs):
            base = s+1+len(ref.ops)
            for i, f in enumerate(rows):
                ref.emit(map_inputs(f, inputs), base+i)
            return list(range(base, base+len(rows)))

        sites = list(range(s))
        bank = block(left, sites)+block(right, sites)
        out, = block(final, block(mixed, sites+bank))
        ref.put(0, s, 1)
        ref.put(2, s, out)
        code = [('const', j, x, None) if op == 0 else ('add' if op == 1 else 'mul', j, j, x)
                for op, j, x in zip(ref.ops, ref.dst, ref.src, strict=True)]
        assert len(code) == k+2
        check(Layout(n, p, k), code, rng.choice((0, 1, 32, 256)), rng, stats, tables)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = Random(182104)
    for test in (census, boundaries, formulas):
        stats = Counter()
        test(rng, stats)
        print(test.__name__, ' '.join(f'{k}={stats[k]}' for k in sorted(stats)), flush=True)
