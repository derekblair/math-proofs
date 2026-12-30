"""Run with python3 -B. Compare eight-bank preparation and offset stacks.

The arena tests take segment sizes as inputs. The collision tests use
small leaf programs, not the graph compiler. Count bit transfers of the
offset stack separately from its control, addressing and allocation.
"""
from collections import Counter
from itertools import permutations, product
from math import prod
from random import Random

from check_archive import c
from check_bias_readback import adc
from check_cut_bank_sink import Sink, write_fee
from check_cut_number import Layout, rename
from check_cut_records import dirty


def retreat(a, x):
    z, fee = adc(a, x, (1 << a)-1)
    y = z % (1 << a) if z >> a else None
    assert y == (x-1 if x else None)
    return y, fee


def arena(widths, slack, rng, stats):
    h = sum(widths)
    a = h.bit_length()
    data = dirty(rng, h+slack)
    old = data[:]
    banks, fresh, starts = [], [], []
    base = copy_fee = zero_fee = 0
    for w in widths:
        starts.append(base)
        pos, bank = 0, bytearray()
        for _ in range(w):
            k, offset = adc(a, base, pos)
            assert k == base+pos < h
            bank.append(data[k])
            pos, step = adc(a, pos, 1)
            copy_fee += offset+step+2*(a+2)+1
        banks.append(bank)
        base, fee = adc(a, base, pos)
        copy_fee += fee+1
        assert base <= h and pos == len(bank) == w
        assert bank == old[base-w:base]

        counter, fee = retreat(a, w)
        zero_fee += fee
        pos, blank = 0, bytearray()
        while counter is not None:
            assert counter+pos+1 == w
            counter, tick = retreat(a, counter)
            blank.append(0)
            pos, step = adc(a, pos, 1)
            zero_fee += a+2+step+tick+1
        zero_fee += 1
        assert pos == w and blank == bytearray(w)
        fresh.append(blank)
    assert len(banks) == len(fresh) == 8
    assert base == h and b''.join(banks)+data[base:] == old == data
    assert b''.join(fresh) == bytearray(h)
    for i, (k, w) in enumerate(zip(starts, widths, strict=True)):
        assert k == sum(widths[:i]) and k+w <= h
        assert all(k+w <= other for other in starts[i+1:])
        if w:
            banks[i][0] ^= 1
            assert data == old and not fresh[i][0]
    assert zero_fee == h*(3*a+3)+8*(a+1)
    assert copy_fee == h*(4*a+5)+8*(a+1) == zero_fee+h*(a+2)
    stats.update(layouts=1, exact=slack == 0, bits=h, empty=widths.count(0),
                 copied=copy_fee, fresh=zero_fee, saved=copy_fee-zero_fee)


def layouts(rng, stats):
    for widths in product(range(3), repeat=8):
        arena(widths, sum(widths) % 2, rng, stats)
    for b in range(1, 12):
        for h in (2**b-1, 2**b, 2**b+1):
            cuts = [0]+sorted(rng.choices(range(h+1), k=7))+[h]
            widths = [y-x for x, y in zip(cuts, cuts[1:])]
            arena(widths, 13, rng, stats)
            arena([0]*7+[h], 0, rng, stats)
    worked = Counter()
    arena([0, 1, 2, 3, 5, 8, 13, 32], 9, rng, worked)
    assert worked['bits'] == 64 and worked['copied'] == 2176 and worked['fresh'] == 1600
    stats.update(worked)


# Trees carry the greatest local scratch index. Sites occupy [0,s).
def leaf(k, code):
    return 'leaf', k, code


def plus(l, r):
    return 'plus', l[1]+r[1]+1, l, r


def minus(l):
    return 'minus', l[1]+1, l


def direct(tree, s):
    """Materialize the complete program using a fresh map at every edge."""
    op, k, l, *rest = tree
    if op == 'leaf':
        return l, 1
    code, depth = direct(l, s)
    left = rename(code, list(range(s+l[1]+1)))
    if op == 'minus':
        return left+[('const', s+1, -1, None), ('mul', s, s, s+1)], depth+1
    r, = rest
    code, other = direct(r, s)
    right = rename(code, list(range(s))+list(range(s+1, s+r[1]+2)))
    return left+right+[('add', s, s, s+1)], 1+max(depth, other)


def nodes(tree):
    if tree[0] == 'leaf':
        return 0, 0
    l, m = nodes(tree[2])
    if tree[0] == 'minus':
        return l, m+1
    r, t = nodes(tree[3])
    return l+r+1, m+t


class Stack:
    def __init__(self, sink, slots, rng):
        self.sink = sink
        self.w = sink.u.k.bit_length()
        self.slots = slots
        self.data = dirty(rng, self.w*slots+7)
        self.pushes = self.transfers = self.columns = self.labels = self.sites = self.peak = 0

    def word(self, j, value=None):
        assert 0 <= j < self.slots
        self.transfers += 1
        if value is None:
            return sum(self.data[j*self.w+i] << i for i in range(self.w))
        assert 0 <= value < 1 << self.w
        for i in range(self.w):
            self.data[j*self.w+i] = value >> i & 1

    def child(self, base, shift):
        b, fee = adc(self.w, base, 0, shift)
        self.pushes += 1
        self.columns += fee
        assert b == base+shift <= self.sink.u.k
        return b

    def label(self, base, x):
        self.labels += 1
        self.columns += 1
        u = self.sink.u
        if x < u.s:
            self.sites += 1
            return u.names[x]
        j, fee = adc(self.w, base, x-u.s)
        self.columns += fee
        assert j <= u.k
        return 'scratch', j

    def send(self, base, op, dst, x, y):
        name = self.label(base, dst)
        if op == 'const':
            self.sink.send(op, name, x)
        else:
            self.sink.send(op, name, self.label(base, x), self.label(base, y))

    def walk(self, tree, j, base):
        op, k, l, *rest = tree
        assert j < self.slots and base+k <= self.sink.u.k
        self.peak = max(self.peak, j+1)
        guard = self.data[:j*self.w]
        s = self.sink.u.s
        if op == 'leaf':
            for gate in l:
                self.send(base, *gate)
        else:
            self.word(j, base)
            self.walk(l, j+1, self.child(base, 0))
            saved = self.word(j)
            assert saved == base
            if op == 'plus':
                self.walk(rest[0], j+1, self.child(saved, 1))
                restored = self.word(j)
                assert restored == saved
                self.send(restored, 'add', s, s, s+1)
            else:
                self.send(saved, 'const', s+1, -1, None)
                self.send(saved, 'mul', s, s, s+1)
        assert self.data[:j*self.w] == guard


def check(tree, n, p, rng, stats, layers=None):
    u = Layout(n, p, tree[1])
    code, peak = direct(tree, u.s)
    limit = max(len(code), u.k+1)+rng.choice((0, 1, 13))
    cap = (limit+1)*(3+3*c(u.s+limit))
    old = dirty(rng, cap+7)
    ref, live = Sink(u, limit, old), Sink(u, limit, old)
    ref.drain(code)
    ref.finish()
    depth = peak if layers is None else layers
    start = rng.randrange(4)
    stack = Stack(live, start+depth, rng)
    before = stack.data[:]
    stack.walk(tree, start, 0)
    live.finish()
    live.same(ref)
    assert live.pos == len(code)+1 and live.src.data[live.pos*live.src.b:] == old[live.pos*live.src.b:]
    assert stack.peak == start+peak <= start+depth
    assert stack.data[:start*stack.w] == before[:start*stack.w]
    assert stack.data[(stack.peak-1)*stack.w:] == before[(stack.peak-1)*stack.w:]
    labels = sum(1 if op == 'const' else 3 for op, *_ in code)
    assert stack.labels == labels <= 3*len(code)
    assert live.cost == live.pos*write_fee(live.src.A, limit+1, live.src.b)+labels*(u.address+u.a+1)
    additions, negations = nodes(tree)
    assert stack.pushes == 2*additions+negations <= 2*len(code)
    assert stack.transfers == 3*additions+2*negations <= 3*len(code)
    w, b = stack.w, limit.bit_length()
    fee = stack.pushes*w+labels*(w+1)
    assert stack.columns+stack.sites*w == fee <= 2*limit*b+3*limit*(b+1)
    assert peak*w <= depth*b and stack.transfers*w <= 3*limit*b
    stats.update(trees=1, gates=len(code), labels=labels, sites=stack.sites, zero_width=w == 0,
                 pushes=stack.pushes, transfers=stack.transfers, traffic=stack.transfers*w,
                 columns=stack.columns, reserved=fee, writer=live.cost)
    stats['peak'] = max(stats['peak'], peak)
    return code


def shapes(rng, stats):
    def trees(d):
        if not d:
            yield leaf(0, [('const', 0, 1, None)])
            return
        for l in trees(d-1):
            yield minus(l)
        for i in range(d):
            for l in trees(i):
                for r in trees(d-1-i):
                    yield plus(l, r)

    for count in range(5):
        for tree in trees(count):
            check(tree, 0, 0, rng, stats)
    for k in (0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65):
        check(leaf(k, []), 0, 0, rng, stats)
        term = leaf(k, [('const', k+2, -1, None), ('add', 2, k+2, 1)])
        for tree in (term, plus(minus(term), term), minus(plus(term, minus(term)))):
            check(tree, 1, 0, rng, stats)


def collision(n, p):
    """Each nonempty leaf multiplies sums of products over its role groups."""
    s = (2+p)*n

    def build(todo, done):
        if not todo:
            code = [('const', s, 1, None)]
            for group in done:
                code.append(('const', s+1, 0, None))
                for x in range(n):
                    code.append(('const', s+2, 1, None))
                    for i in group:
                        code.append(('mul', s+2, s+2, (2+i)*n+x))
                    code.append(('add', s+1, s+1, s+2))
                code.append(('mul', s, s, s+1))
            return leaf(2 if done else 0, code)
        first, *pending = todo
        top = build(pending, done+[first])
        rest = leaf(0, [('const', s, 0, None)])
        for i in reversed(range(len(pending))):
            merged = pending[:i]+[first+pending[i]]+pending[i+1:]
            rest = plus(rest, build(merged, done))
        return plus(top, minus(rest))

    return build([(i,) for i in range(p)], [])


def signed(rng, stats):
    for p in range(6):
        for n in (max(0, p-1), p+1):
            tree = collision(n, p)
            code = check(tree, n, p, rng, stats, (p+1)*(p+2)//2)
            s = (2+p)*n
            inputs = [rng.randrange(-3, 4) for _ in range(s)]
            regs = inputs+[rng.randrange(1, 5) for _ in range(tree[1]+1)]
            for op, j, x, y in code:
                regs[j] = x if op == 'const' else regs[x]+regs[y] if op == 'add' else regs[x]*regs[y]
            total = sum(prod(inputs[(2+i)*n+x] for i, x in enumerate(inj))
                        for inj in permutations(range(n), p))
            assert regs[:s] == inputs and regs[s] == total
            stats.update(negative=total < 0, zero=not total, positive=total > 0)
            if p == 5 and n == 6:
                stats.update(example=total, example_gates=len(code), example_bits=tree[1].bit_length())
    assert stats['negative'] and stats['positive'] and stats['zero']


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = Random(182526)
    for test in (layouts, shapes, signed):
        info = Counter()
        test(rng, info)
        print(test.__name__, ' '.join(f'{k}={info[k]}' for k in sorted(info)), flush=True)
