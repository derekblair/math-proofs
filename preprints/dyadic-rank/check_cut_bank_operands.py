"""Run python3 -B. Test packed factor reads including inherited projections.

Recurse with address pairs and the two directory roots from each source
cut. Only the independent oracle retains formulas. Lookup and scatter,
incidence data and row pointers have separate meters. The recursion,
sorting, frame selection and disconnected oracle storage use Python.
"""
from collections import Counter
from random import Random
from unittest.mock import patch

import check_cut_bank_delivery as delivery
import check_cut_net as net
from check_cut_bank_coeff import PackedFlow
from check_cut_bank_grid import ZERO, ONE, ADD, MUL, UP, END
from check_cut_bank_layers import tokens
from check_cut_bank_moment import Port
from check_cut_bank_paths import prepare, reopen
from check_cut_bank_scan import Coupled
from check_cut_build import strip
from check_cut_file import File, port
from check_cut_head_bank import Bank
from check_cut_padding import padded
from check_cut_panel_words import route
from check_cut_pivot import depth, rank
from check_cut_records import dirty
from check_rank_scale import scale
from check_tiled import coefficients


def digits(b, x):
    assert 0 <= x < 1 << b
    for _ in range(b):
        yield from (ONE, UP, ONE, ADD, UP)
    yield ZERO
    for i in reversed(range(b)):
        yield MUL
        if x >> i & 1:
            yield from (UP, ONE, ADD)


def slots(n, b, rng):
    size = n*b
    return File(dirty(rng, size+7), 0, size.bit_length(), n, b)


class Rows:
    """Pack each of the two sorted orientations in reverse scan order."""
    def __init__(self, rows, raw_size, rng):
        n = len(rows)
        self.data = a = Bank(n, (n+raw_size)*n.bit_length(), rng)
        self.head = slots(n, a.width, rng)
        before = a.bits[:]
        ptrs, stop = a.stage(0, [reversed(row) for row in rows])
        self.head.seed(ptrs)
        assert a.bits[stop:] == before[stop:]
        assert a.cost == (n+sum(map(len, rows)))*a.stamp
        self.old = a.bits[:], self.head.data[:]
        self.setup = a.cost+self.head.price()

    def scan(self, x):
        a = self.data
        pos = self.head.read(x)
        for _ in range(a.n+1):
            item, pos = a.transfer(pos)
            if item is None:
                return
            yield item
        raise AssertionError("missing row terminator")


def bank_inputs(tree, root, s, t, banks):
    """Use packed support paths for merge, interpolation and selected rows."""
    stats = Counter()

    class Row:
        def __init__(self, x):
            self.x = x

        def __getitem__(self, field):
            assert field in (0, 1)
            return self if field else tree.keys(root, self.x, stats)

    def fetch(obj, x, h):
        assert h == tree.h
        if isinstance(obj, Row):
            return True if tree.edge(root, obj.x, x) else None
        assert obj == root
        return Row(x)

    with patch.object(delivery, 'fetch', fetch):
        return delivery.pull(root, s, t, tree.n, banks, Counter())


class Live:
    def __init__(self, raw, order, p, q, b, rng):
        aux = Counter()
        panels = list(route(raw, order, aux))
        self.n = n = len(raw)
        self.p, self.q, self.b, self.h = p, q, b, depth(n)
        self.stats = Counter(hosts=1)
        self.r = max([1]+[rank([raw[x] for x in s], t) for s, t in panels])
        self.tree = prepare(raw, panels, 2*aux['route_limit'], 8*n, rng, Counter())
        self.roots = reopen(self.tree, panels, Counter())
        self.banks = Coupled(q, b, 0, 0, 2*self.r, 7, Counter())
        self.pool = {}
        self.rng = rng
        self.e = sum(map(len, raw))
        out = [sorted(set(row)) for row in raw]
        inc = [[x for x in range(n) if y in out[x]] for y in range(n)]
        self.rows = [Rows(rows, self.e, rng) for rows in (out, inc)]
        self.mass = [1+len(a)+len(c) for a, c in zip(out, inc, strict=True)]
        self.cell = port((n*b).bit_length(), n, b)
        self.guard = (self.h+3)*self.tree.step+1
        self.rate = self.rows[0].data.read+1+self.guard+self.cell

    def store(self, d, side, i, tag, xs, values):
        key = d, side, i, tag
        if key in self.pool:
            self.stats['reused'] += 1
        else:
            self.pool[key] = slots(self.n, self.b, self.rng)
        file = self.pool[key]
        before = file.data[:]
        for x in reversed(xs):
            file.put(x, values[x])
        for x in range(self.n):
            if x not in xs:
                block = slice(x*self.b, (x+1)*self.b)
                assert file.data[block] == before[block]
        assert file.data[file.end:] == before[file.end:]
        self.stats['writes'] += len(xs)
        return file

    def fetch(self, root, file, x):
        before = self.tree.cost
        hit = self.tree.present(root, x)
        fee = self.tree.cost-before+1
        assert fee <= self.guard
        self.stats.update(probes=1, guard_fee=fee, misses=not hit)
        if hit:
            value = file.read(x)
            assert value < self.q
            self.stats.update(reads=1, zero_hits=not value, nonbinary=value > 1)
            return value
        return None

    def part(self, tag, col, x, role):
        project, pair = col
        root, file = pair[tag]
        if project != tag:
            val = self.fetch(root, file, x)
            self.stats.update(direct=1, units=1)
            yield from digits(self.b, 0 if val is None else val)
            return
        yield ZERO
        self.stats.update(rows=1, units=1)
        for y in self.rows[tag].scan(x):
            self.stats.update(entries=1, units=1)
            val = self.fetch(root, file, y)
            if val is not None:
                yield UP
                yield from digits(self.b, val)
                yield from (UP, (3, (role+2)*self.n+y), MUL, ADD)

    def table(self, s, t, cols):
        for tag in (0, 1):
            for side, shore in enumerate((sorted(s), sorted(t))):
                for x in shore:
                    for role in range(self.p):
                        for col in cols+[None]:
                            if tag != side or col is None:
                                yield ZERO
                            else:
                                yield from self.part(tag, col, x, role)
                            yield UP
        yield END

    def walk(self, vs, d, inherited):
        if not d:
            return
        l, r = vs[:len(vs)//2], vs[len(vs)//2:]
        jobs = []
        for side, (s, t) in enumerate(((l, r), (r, l))):
            a, c = self.roots[tuple(s), tuple(t)], self.roots[tuple(t), tuple(s)]
            terms = bank_inputs(self.tree, a, s, t, self.banks)
            assert len(terms) <= self.r
            first, second = [], []
            for i, (left, right) in enumerate(terms):
                pair = ((a, self.store(d, side, i, 0, s, left)),
                        (c, self.store(d, side, i, 1, t, right)))
                first.append((0, pair))
                second.append((1, pair))
            cols = inherited+first+second
            self.stats.update(cuts=1, terms=len(terms), ancestor_uses=len(inherited),
                              reserve=2*sum(self.mass[x] for x in vs)*self.p*(len(cols)+1))
            jobs.append((s, t, cols, inherited+second))
        for s, _, _, child in jobs:
            yield from self.walk(s, d-1, child)
        for s, t, cols, _ in jobs:
            yield self.table(s, t, cols)

    def result(self, original=None):
        n, b, d, p, r, st = self.n, self.b, self.h, self.p, self.r, self.stats
        for rows in self.rows:
            assert rows.old == (rows.data.bits, rows.head.data)
        assert self.tree.image == (self.tree.data, self.tree.roots)
        assert len(self.pool) <= 4*d*r
        assert sum(f.writes for f in self.pool.values()) == st['writes'] <= 2*d*n*r
        assert sum(f.reads for f in self.pool.values()) == st['reads']
        files = sum(f.price() for f in self.pool.values())
        assert files == self.cell*(st['reads']+st['writes'])
        assert st['reads']+st['misses'] == st['probes'] == st['direct']+st['entries']
        assert st['units'] <= st['reserve'] <= 4*d*(n+2*self.e)*p*(d+2)*r
        setup = sum(row.setup for row in self.rows)
        incidence = sum(row.data.cost for row in self.rows)
        heads = sum(row.head.price() for row in self.rows)
        H = self.rows[0].data.width
        ptr = port((n*H).bit_length(), n, H)
        assert heads == (2*n+st['rows'])*ptr
        charged = files+st['guard_fee']+incidence+heads-setup+st['entries']+st['rows']
        reserve = st['writes']*self.cell+st['reserve']*(self.rate+ptr)
        Q = self.e*r+(n+1)*scale(r, p)
        assert charged <= reserve <= Q*(4*d*self.cell+8*d*p*(d+2)*(self.rate+ptr))
        if original is not None:
            assert Q <= 4*(sum(map(len, original))*r+(len(original)+1)*scale(r, p))
        st.update(setup=setup, charged=charged, bound=reserve, file_bits=len(self.pool)*n*b)
        return st


def oracle(raw, order, p, q, b, stats):
    adj = list(map(set, raw))
    inc = [{x for x, row in enumerate(adj) if y in row} for y in order]
    incoming = dict(zip(order, inc, strict=True))
    n = len(raw)

    def step(vs, d, carry):
        if not d:
            return
        a, c = vs[:len(vs)//2], vs[len(vs)//2:]
        jobs = []
        for s, t in ((a, c), (c, a)):
            _, factors = strip(adj, s, t, q, b, stats)
            bank, child = [], []
            for role, old in enumerate(carry):
                def product(col, row):
                    return net.gather([net.mul(col[i], net.leaf((role+2)*n+i))
                                       for i in sorted(row & col.keys())])
                first = [({x: product(u, adj[x]) for x in s}, v) for u, v in factors]
                second = [(u, {y: product(v, incoming[y]) for y in vs}) for u, v in factors]
                bank.append(old+first+second)
                child.append(old+second)
            jobs.append((s, t, child, bank))
        for s, _, child, _ in jobs:
            yield from step(s, d-1, child)
        for s, t, _, bank in jobs:
            vs2 = sorted(s)+sorted(t)
            formulas = [item[side][x] if item and x in shore else net.ZERO
                        for side, shore in enumerate((s, t)) for x in vs2
                        for col in bank for item in col+[None]]
            yield tokens(formulas, range((p+2)*n))

    yield from step(order, depth(n), [[] for _ in range(p)])


def check():
    rng, stats, ref = Random(182574), Counter(), Counter()
    for n in range(10):
        for q in (3, 5, 17):
            order = rng.sample(range(n), n)
            raw = [rng.choices([y for y in range(n) if x != y], k=rng.randrange(n+1))
                   if n > 1 else [] for x in range(n)]
            if n == 8:
                order = list(range(n))
                raw = [[y for y in range(n) if x % 4 != y % 4] for x in order]
            p, b = 3+n%3, q.bit_length()+n%2
            ctx = Live(raw, order, p, q, b, rng)
            for actual, expected in zip(ctx.walk(order, depth(n), []),
                                        oracle(raw, order, p, q, b, ref), strict=True):
                for a, e in zip(actual, expected, strict=True):
                    assert a == e
                    stats['tags'] += 1
            stats.update(ctx.result())
    assert ref['drops'] and stats['reused'] and stats['nonbinary'] and stats['ancestor_uses']
    print('families', dict(stats, drops=ref['drops']), flush=True)


def doubled():
    raw = [[y for y in range(5) if x != y] for x in range(5)]
    raw[1] += [0, 3]
    order, p, q = [4, 1, 0, 3, 2], 3, 3
    ext, _ = padded(raw, order, p, Counter())
    seq = order+[x+5 for x in order]
    tensor = coefficients()
    ctx = Live(ext, seq, p, q, q.bit_length(), Random(182575))
    tables = ctx.walk(seq, depth(len(seq)), [])
    ref = net.build(ext, seq, p, q, tensor, Counter())

    class Flow(PackedFlow):
        def table(self, formulas, width, exact):
            if width <= 1 or formulas[-1] != net.ZERO:
                return super().table(formulas, width, exact)
            stream = next(tables)
            expected = tokens(formulas, range(self.s))

            def events():
                for a, e in zip(stream, expected, strict=True):
                    assert a == e
                    ctx.stats['tags'] += 1
                    tag, key = a
                    yield tag, (0, key) if tag == 3 else None

            base = self.stage([(None, self.s)], events(), width, exact)
            ctx.stats.update(tables=1, bank_gates=exact)
            return [Port(base, width, i) for i in range(width)]

    with patch.object(net, 'Layers', lambda *args: Flow(*args, len(ref.ops)-2, Counter())):
        live = net.build(ext, seq, p, q, tensor, Counter())
    assert next(tables, None) is None and ctx.stats['cuts'] == ctx.stats['tables'] == 30
    assert (live.ops, live.dst, live.src, live.ends) == (ref.ops, ref.dst, ref.src, ref.ends)
    print('doubled', dict(ctx.result(raw), gates=len(live.ops)), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
    doubled()
