"""Run with python3 -B. Check one-word layer emission and dense input maps.

The supplier specifies the register names, layer shapes and recursive
formulas. Only the consumer uses the token interface. Count installation,
lookup, cursor and tag charges separately from the resulting instructions.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import prod
from random import Random

from check_bias_readback import adc
from check_cut_file import File, port
from check_cut_layers import Layers, cells, count, direct, leaf, levels, moments, times, total
from check_cut_number import Layout
from check_cut_records import dirty
from check_tiled import coefficients

tensor = cache(coefficients)


def square(batch, depth):
    """Input shapes in the order the pre, scalar and post tables run."""
    d = 4**depth
    if depth == 0:
        yield 'scalar', [(2, *batch, 1, 1)]
    else:
        yield 'pre', [(2, *batch, d, d)]
        yield from square((*batch, 48), depth-1)
        yield 'post', [(*batch, 48, d//4, d//4)]


def grid(d, z, e):
    batch = count(z, d), count(e, d)
    m = levels(d)
    yield 'pad', [(d, z), (z, e)]
    yield from square(batch, m)
    yield 'sum', [(*batch, 4**m, 4**m)]


def pair(l, r, p, rank):
    d, e = rank**(p//2), rank**(p-p//2)
    for side in (l, r):
        yield 'shore', [(2+p, l+r), (2, l+r, p, rank)]
        yield from grid(d, side, e)
    yield 'dot', [(d, e), (d, e)]


def index(key):
    """Concatenate the two summands and flatten each product in row order."""
    base, shape, digits = key
    i = 0
    for d, x in zip(shape, digits, strict=True):
        assert 0 <= x < d
        i = i*d+x
    return base+i


def install(u, shapes, names, rng, stats):
    """Supply all map entries, including unused slots and aliases."""
    j = rng.randrange(6)
    end = j+len(names)*u.a
    data = dirty(rng, end+9)
    old = data[:]
    image = File(data, j, end.bit_length(), len(names), u.a)
    keys, cost = [], 0
    for shape in shapes:
        base = len(keys)
        for digits in product(*map(range, shape)):
            key = base, shape, digits
            i = index(key)
            assert i == len(keys)
            keys.append(key)
            label, fee = u.label(u.names[names[i]])
            image.put(i, label)
            cost += fee
        assert len(keys) == base+prod(shape)
    assert len(keys) == len(names) and image.view() == list(names)
    assert data[:j] == old[:j] and data[end:] == old[end:]
    cost += image.price()
    unit = port(image.A, image.size, u.a)
    assert cost == len(names)*(unit+u.address+u.a+1)
    stats.update(installed=len(names), install_fee=cost, map_bits=end-j,
                 aliases=len(names)-len(set(names)), narrow=len(names).bit_length() > u.a)
    return image, keys, cost


# Tags 0, 1 and 2 denote -1, 0 and 1. Children and row boundaries share UP.
COPY, UP, ADD, MUL, END = range(3, 8)


def tokens(formulas, keys):
    def visit(f):
        op, x, *ys = f
        if op == 'const':
            assert x in (-1, 0, 1)
            yield x+1, None
        elif op == 'leaf':
            yield COPY, keys[x]
        else:
            assert op in ('add', 'mul')
            yield from visit(x)
            yield UP, None
            yield from visit(ys[0])
            yield ADD if op == 'add' else MUL, None

    for f in formulas:
        yield from visit(f)
        yield UP, None
    yield END, None


def consume(tape, stream, u, image, s):
    """One moving word. The map and stream have no expression stack."""
    x, w = s, (u.k+1).bit_length()
    tags = moves = back = 0
    for tag, key in stream:
        assert 0 <= tag < 8 and s <= x <= u.k+1 < 1 << w
        tags += 3
        if tag == END:
            return x, tags, moves, back
        assert x <= u.k
        if tag == UP:
            x, fee = adc(w, x, 0, 1)
            moves += fee
        elif tag in (ADD, MUL):
            word, fee = adc(w, x, (1 << w)-1)
            assert word >> w
            prev = word % (1 << w)
            tape.put(1 if tag == ADD else 2, u.s+prev, u.s+x)
            moves += fee
            x = prev
        elif tag == COPY:
            label = image.read(index(key))
            name, fee = u.back(label)
            assert name == u.names[label] and label < u.s+s
            back += fee
            tape.put(0, u.s+x, 1)
            tape.put(2, u.s+x, label)
        else:
            tape.put(0, u.s+x, tag-1)
    raise AssertionError('No end tag')


class Stream(Layers):
    """Supply local input numbers to the unchanged square and grid routines."""
    def __init__(self, ref, n, p, names, shapes, rng, stats):
        super().__init__(len(names), ref.q, ref.b, tensor(), stats)
        self.rng, self.base = rng, ref.base
        self.next = self.base-(2+p)*n
        self.layout = Layout(n, p, self.next+len(ref.ops)-1)
        self.inputs = self.current = list(names)
        self.sums, self.shapes = [], iter(shapes)

    def table(self, formulas, width, exact):
        name, shapes = next(self.shapes)
        names = self.inputs if name == 'shore' else self.sums if name == 'dot' else self.current
        start = len(self.ops)
        s, u = self.next, self.layout
        assert 0 <= s == self.base+start-u.s and s+exact <= u.k+1
        assert all(0 <= i < u.s+s for i in names)
        image, keys, setup = install(u, shapes, names, self.rng, self.stats)
        old, cost = image.data[:], image.price()
        x, tags, moves, back = consume(self, tokens(formulas, keys), u, image, s)
        assert x == s+width <= u.k+1 and start+exact == len(self.ops)
        assert image.data == old and image.writes == len(names)
        copies = image.reads
        joins = (exact-width-copies)//2
        w = (u.k+1).bit_length()
        self.next, fee = adc(w, s, exact)
        assert x <= self.next == s+exact and fee == w
        assert tags == 3*(3*joins+2*width+1) <= 3*(2*exact+1)
        assert moves == (exact-copies)*w and 2*copies <= exact
        lookup = image.price()-cost+back
        rate = port(image.A, image.size, u.a)+2*u.a+1+u.index
        assert lookup == copies*rate
        paid = setup+tags+moves+lookup+fee
        bound = setup+3*(2*exact+1)+exact*w+exact//2*rate+w
        assert paid <= bound
        self.stats.update(layers=1, gates=exact, rows=width, empty=not width, copies=copies,
                          joins=joins, lookup_fee=lookup, cursor=moves, tags=tags,
                          advance=fee, paid=paid, bound=bound, one_past=x == u.k+1,
                          zero_width=u.a == 0)
        self.stats[name+'_rows'] += width
        self.ends.append(len(self.ops))
        self.current = list(range(u.s+s, u.s+x))
        if name == 'sum':
            # The two products can be separated by a long interval of scratch.
            self.sums.extend(self.current)
            return range(len(self.sums)-width, len(self.sums))
        return range(width)

    def compare(self, ref, out):
        assert next(self.shapes, None) is None and out == self.current
        assert self.ops == ref.ops and self.dst == ref.dst and self.src == ref.src
        assert self.ends == ref.ends and self.next == self.layout.k+1


def limits(rng, stats):
    # More slots than register labels, with a zero-bit label in the empty case.
    for width in (0, 1, 2, 3, 6, 7, 8, 14, 15, 16, 30, 31, 32, 63, 64):
        for copy in (False, True):
            ref = Layers(0, 3, 2, tensor(), Counter())
            ref.base = 1
            fs = [('const', i % 3-1) for i in range(width)]
            out = ref.table(fs+[leaf(0)]*copy, width+copy, width+2*copy)
            live = Stream(ref, 0, 0, [0]*64, [('test', [(8, 8)])], rng, stats)
            live.table(fs+[leaf(63)]*copy, width+copy, width+2*copy)
            live.compare(ref, out)
    assert stats['zero_width'] and stats['narrow'] and stats['one_past']


def grids(rng, stats):
    for q, d, z, e in ((3, 1, 0, 3), (5, 1, 3, 4), (3, 3, 5, 4),
                       (17, 4, 4, 4), (3, 2, 2, 0)):
        size = d*z+z*e
        names = rng.sample(range(size), size)
        if names:
            names[::4] = [0]*len(names[::4])
        ref = Layers(size, q, q.bit_length(), tensor(), Counter())
        out = ref.grid(names, d, z, e)
        live = Stream(ref, size//2, 0, names, grid(d, z, e), rng, stats)
        live.grid(range(size), d, z, e)
        live.compare(ref, out)
        values = [(rng.randrange(q), rng.randrange(q)) for _ in names]
        v = [values[j] for j in names]
        expected = [total((times(v[i*z+k], v[d*z+k*e+j], q) for k in range(z)), q)
                    for i, j in cells(d, e)]
        assert live.replay(values, out) == expected
        stats.update(duals=len(out))
    assert stats['padding'] and stats['empty_batches'] and stats['pre_rows'] and stats['post_rows']


def products(rng, stats):
    for q, left, right, p, r in ((3, 0, 1, 0, 2), (3, 2, 2, 3, 2),
                                 (5, 3, 2, 4, 2), (17, 2, 3, 12, 1)):
        size = (left+right)*(2+p+2*p*r)
        names = rng.sample(range(size), size)
        ref = Layers(size, q, q.bit_length(), tensor(), Counter())
        out = moments(ref, left, right, p, r, names)
        live = Stream(ref, left+right, p, names, pair(left, right, p, r), rng, stats)
        moments(live, left, right, p, r)
        live.compare(ref, out)
        for _ in range(3):
            values = [(rng.randrange(q), rng.randrange(q)) for _ in names]
            v = [values[j] for j in names]
            expected = direct(v, left, right, p, r, q)
            assert live.replay(values, out) == [expected]
            stats.update(duals=1, tangent=bool(expected[1]))
    assert stats['tangent'] and stats['dot_rows'] == 4


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = Random(182537)
    for test in (limits, grids, products):
        info = Counter()
        test(rng, info)
        print(test.__name__, ' '.join(f'{k}={info[k]}' for k in sorted(info)), flush=True)
