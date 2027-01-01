"""Run python3 -B with assertions. Compile a doubled field circuit once per prime.

A 25-bit heap holds both the graph and the compiler's work arrays. The
callee is a chain of descriptors with stable absolute operands. Flip the
links during evaluation and restore them during differentiation. The
collision machine supplies a new initializer for each use of this chain.
This is an alternative to moving a destructive program into each call.

The file, digit machine, fixed tensor and final CRT spans are separate.
Count logical transfers, including the product stack and vector caller.
Control, index and field arithmetic outside Finish use Python. Observers
never supply the graph, ports, collision groups, derivatives or output.
"""
from collections import Counter
from functools import lru_cache
from math import factorial
from random import Random
from unittest.mock import patch

import check_cut_bank_reserve as reserve
import check_cut_word_pivot as arithmetic
from check_bias_readback import adc
from check_cut_bank_acquire import encode
from check_cut_bank_choices import DOWN, UP, counts, machine
from check_cut_bank_finish import Finish
from check_cut_bank_pulses import oracle
from check_cut_bank_translate import Slab
from check_cut_bit_compiler import Heap
from check_cut_odd import screen
from check_cut_padding import direct, padded
from check_cut_quotient import reference
from check_cut_uniform import independent
from check_cut_uniform_pivot import Graph
from check_cut_uniform_square import Trace
from check_tiled import coefficients


class Doubled(Graph):
    """Extend sorted, deduplicated rows in ordinal order on the same heap."""
    def __init__(self, g):
        m, n = g.m, g.n
        self.m, self.n, self.e = m, 2*n, g.e+2*n
        self.order, self.offset = m.reserve(2*n), m.reserve(2*n+1)
        anchor = n+n//2
        for i in range(2*n):
            m[self.order+i] = m[g.order+i % n]+n*(i//n)
            m[self.offset+i] = m.top
            if i < n:
                for j in g.row(i):
                    m.push(j)
                m.push(anchor)
            elif i == anchor:
                for j in range(n):
                    m.push(j)
        m[self.offset+2*n] = m.top
        self.anchor = m[self.order+anchor]


class Body(Trace):
    """Six words per descriptor. The link initially points to its successor.
    If x is zero, c is a literal. Otherwise c=q means product and c<q
    means x+c*y. The last two words hold the primal and the adjoint.
    """
    def __init__(self, g, p, q, tensor, stats):
        self.first = self.literals = 0
        m = g.m
        self.ports = m.reserve(2*g.n*(p+2))
        super().__init__(m, q, tensor)

        def site(role, x):
            return self.ports+2*(role*g.n+m[g.order+x])

        self.out = independent(g, self, p, tuple((i,) for i in range(p)), site, stats)
        self.count = self.literals+self.ops
        assert self.first and self.last and self.out
        stats.update(descriptors=self.count, gates=self.ops, products=self.products,
                     literals=self.literals)

    def issue(self, x, y, c):
        m, j = self.m, self.m.top+4
        if self.last:
            m[self.last-4] = j
        else:
            self.first = j
        for word in (0, x, y, c, 0, 0):
            m.push(word)
        self.last = j
        return j

    def leaf(self, v):
        self.literals += 1
        return self.issue(0, 0, v % self.q)

    def gate(self, x, y, c=1):
        assert 0 <= c <= self.q and 0 < min(x, y) and max(x, y)+1 < self.m.top
        self.ops += 1
        self.products += c == self.q
        return self.issue(x, y, c)

    def play(self, stats):
        m, q, j, prev = self.m, self.q, self.first, 0
        r, w = m.reads, m.writes
        for _ in range(self.count):
            assert j and (not prev or prev+1 < j-4)
            nxt, x, y, c = m[j-4], m[j-3], m[j-2], m[j-1]
            if x:
                a, b = m[x], m[y]
                v = (a*b if c == q else a+c*b) % q
            else:
                assert not y and c < q
                v = c
            m[j-4], m[j], m[j+1] = prev, v, 0
            prev, j = j, nxt
        assert not j and prev == self.last
        value = m[self.out]
        m[self.out+1] = 1
        j, nxt = prev, 0
        for _ in range(self.count):
            assert j and (not nxt or j+1 < nxt-4)
            prev, x = m[j-4], m[j-3]
            if x:
                y, c, g = m[j-2], m[j-1], m[j+1]
                dx, dy = (m[y], m[x]) if c == q else (1, c)
                m[x+1] = (m[x+1]+dx*g) % q
                m[y+1] = (m[y+1]+dy*g) % q
            m[j-4] = nxt
            nxt, j = j, prev
        assert not j and nxt == self.first
        reads = 6*self.count+7*self.ops+2*self.products+1
        writes = 4*self.count+2*self.ops+1
        assert (m.reads-r, m.writes-w) == (25*reads, 25*writes)
        stats.update(played=self.count, playback_reads=reads, playback_writes=writes)
        return value


def invoke(body, p, n, anchor, weights, answer, space, k, stats):
    """Build products on a postfix stack. Pull back without any division."""
    m, q, mark = body.m, body.q, body.m.top
    roots = m.reserve((k+2)*n)
    stack = m.reserve(p)
    begin = m.top
    for i in range(n*(p+2)):
        m[weights+2*i+1] = 0
    for role in range(p+2):
        for x in range(2*n):
            if role >= k+2:
                value = int(x == anchor)
            elif x >= n:
                value = 0
            else:
                if role < 2:
                    root = weights+2*(role*n+x)
                else:
                    depth = 0
                    for t in space.postfix(role-2):
                        if t == '*':
                            assert depth >= 2
                            depth -= 2
                            u, v = m[stack+depth], m[stack+depth+1]
                            m.push(u)
                            m.push(v)
                            j = m.push(m[u]*m[v] % q)
                            m.push(0)
                        else:
                            j = weights+2*((t+2)*n+x)
                        assert depth < p
                        m[stack+depth] = j
                        depth += 1
                    assert depth == 1
                    root = m[stack]
                m[roots+role*n+x] = root
                value = m[root]
            port = body.ports+2*(role*2*n+x)
            m[port], m[port+1] = value, 0
    assert m.top == begin+4*n*(p-k)
    m[answer] = body.play(stats)
    for role in range(k+2):
        for x in range(n):
            root = m[roots+role*n+x]
            m[root+1] = m[body.ports+2*(role*2*n+x)+1]
    for pos in range(m.top-4, begin-1, -4):
        u, v, g = m[pos], m[pos+1], m[pos+3]
        m[u+1] = (m[u+1]+m[v]*g) % q
        m[v+1] = (m[v+1]+m[u]*g) % q
    for i in range(n*(p+2)):
        m[answer+1+i] = m[weights+2*i+1]
    stats.update(initializer_products=n*(p-k))
    stats['heap_peak'] = max(stats['heap_peak'], m.top)
    m.resume(mark)


def caller(g, double, p, body, rng, observe, stats):
    """Run the collision machine on value and gradient slots."""
    n, m, q = g.n, g.m, body.q
    size = 1+n*(p+2)
    slots, weights = m.reserve((2*p+2)*size), m.reserve(2*(size-1))
    for i in range(size-1):
        m[weights+2*i] = g.weight(i) % q
    offset = 0

    def call(space, k):
        answer = slots+offset*size
        invoke(body, p, n, double.anchor, weights, answer, space, k, stats)
        observe(answer)
        yield 'done',

    for event in machine(p, 0, rng, stats, call, n):
        if event in (UP, DOWN):
            offset += 1 if event == UP else -1
            assert 0 <= offset <= 2*p
        elif event != ('done',):
            op, j, x, y = event
            dst = slots+(offset+j)*size
            if op == 'const':
                assert x in (0, -1)
                for i in range(size):
                    m[dst+i] = x % q if not i else 0
            else:
                assert j == x == 0 and y == 1
                if op == 'add':
                    for i in range(size):
                        m[dst+i] = (m[dst+i]+m[dst+size+i]) % q
                else:
                    assert op == 'mul'
                    # The second operand is always the constant -1.
                    a = m[dst+size]
                    assert a == q-1
                    for i in range(size):
                        m[dst+i] = m[dst+i]*a % q
            stats.update(vector_steps=1)
    assert offset == 0
    return slots


def caller_counts(n, p):
    """Transfers outside playback and compilation, for one prime.

    For a call with k groups there are n*(k+2) ordinary roots and n*(p-k)
    products. Each product needs four forward reads and seven backward
    reads. Each internal node adds two constant writes, one negation and
    one addition of whole vectors. Each merge branch adds one addition.
    """
    s, calls = n*(p+2), factorial(p)
    edges, merges, *_ = counts(p, n)
    internal = edges+1-calls
    products = n*merges
    roots = s*calls-products
    steps = 4*internal+calls-1
    reads = 3*roots+11*products+(p*n*calls-products)+s*calls
    reads += 2*edges*(s+1)+internal*(s+2)+s
    writes = 3*roots+7*products+calls*(p+6*s+n*p+1)
    writes += (2*p+2+steps)*(s+1)+3*s
    return reads, writes, steps, products


def grouped(raw, rows, p):
    """Enumerate recursive calls independently, in the collision tree order."""
    def roles(t):
        return (t+2,) if isinstance(t, int) else roles(t[0])+roles(t[1])

    def leaf(groups):
        yield 'check', direct(raw, rows, [roles(t) for t in groups])

    for event in oracle(list(range(p)), [], leaf, 0):
        if event[0] == 'check':
            value, grad = event[1]
            yield [value]+grad


def check():
    n, p, limit = 6, 3, 2
    rng, stats = Random(182623), Counter()
    raw = [[2, 3, 4, 2], [], [1, 1], [1], [1], []]
    order = [0, 2, 1, 3, 4, 5]
    rows = [[1]*n, [-1]*n, [0, 1, -2, -1, 2, 0], [1, 0, 0, 2, 1, 1], [1, 1, 2, -1, 1, 2]]
    pairs = [(x, y) for x, row in enumerate(raw) for y in row]
    for i, x in enumerate(order):
        pairs.insert(2*i, (n, x))
    src = encode(n, limit, sum(rows, []), pairs)
    m = Heap()
    g = Graph(m, n, p, limit, src)
    double = Doubled(g)
    mark = m.top
    prefix = [m.peek(i) for i in range(mark)]
    # Independent checks of the expanded rows and merged calls.
    ext, anchor = padded(raw, order, p, Counter())
    seq = order+[n+x for x in order]
    assert double.anchor == anchor
    for i, x in enumerate(seq):
        assert m.peek(double.order+i) == x
        lo, hi = m.peek(double.offset+i), m.peek(double.offset+i+1)
        assert [m.peek(j) for j in range(lo, hi)] == [j for j, y in enumerate(seq) if y in ext[x]]
    total, grad, pins = reference(raw, rows, Counter())
    assert total == -4 and min(pins) < 0
    assert any(x == 0 and v for x, v in zip(sum(rows, []), grad, strict=True))
    expected = list(grouped(raw, rows, p))
    assert len(expected) == factorial(p)
    s, radius = n*(p+2), (n*limit)**(p+2)
    qs, b, sieve = screen((2*radius).bit_length())
    count, modulus = 0, 1
    while modulus <= 2*radius:
        modulus *= qs[count]
        count += 1
    wide = b*count+1
    slab = Slab([0]*5+[s*b, 0, s*wide], 3, 5, rng, Counter())
    f = Finish(slab, n, p, b, wide, radius)
    tensor = coefficients()
    stats.update(file=len(src), setup_reads=m.reads//25, setup_writes=m.writes//25)
    for q in qs[:count]:
        m.resume(mark)
        r, w, st = m.reads, m.writes, Counter()
        body = Body(double, p, q, tensor, st)
        st.update(compiler_reads=(m.reads-r)//25, compiler_writes=(m.writes-w)//25)
        assert st['rank'] == 1 and st['short'] and st['nontrivial']
        calls = iter(expected)

        def observe(answer):
            want = next(calls)
            assert all(m.peek(answer+i) == v % q for i, v in enumerate(want))
            st.update(grouped_gradients=s)

        out = caller(g, double, p, body, rng, observe, st)
        assert next(calls, None) is None
        assert st['calls'] == factorial(p) and st['played'] == st['calls']*body.count
        assert st['heap_peak']*25 < 1 << 25 and prefix == [m.peek(i) for i in range(mark)]
        assert m.peek(out) == total % q
        for i in range(s):
            v = m[out+i+1]
            assert v == grad[i] % q
            slab.word(5, i, b, v)
        slab.audit({5: (0, s)}, {5: b})
        f.step(q, g.weight)
        print('prime', q, body.count, st['calls'], st['tiles'], st['heap_peak'], flush=True)
        stats['heap_peak'] = max(stats['heap_peak'], st.pop('heap_peak'))
        stats['digit_peak'] = max(stats['digit_peak'], st.pop('peak'))
        st.pop('rank')
        stats.update(st)
    f.compact()
    assert [f.read(*divmod(i, n)) for i in range(s)] == pins
    assert f.modulus == modulus and f.stats['rounds'] == count
    assert g.meter.cost == (len(src)+(2*count-1)*s*g.h)*(2*g.b+1)
    assert slab.stats['access'] == f.stats['access']+s*count*f.rate(5, b)
    reads, writes = m.reads//25, m.writes//25
    cr, cw, steps, products = caller_counts(n, p)
    assert stats['vector_steps'] == count*steps
    assert stats['initializer_products'] == count*products
    for kind, number, price in (('reads', reads, cr), ('writes', writes, cw)):
        rest = number-sum(stats[key+'_'+kind] for key in ('setup', 'compiler', 'playback'))
        assert rest == count*price
        stats['caller_'+kind] = rest
    print('heap', dict(sorted(stats.items())))
    print('delivery', dict(heap_reads=reads, heap_writes=writes, file_access=g.meter.cost,
                           sieve=sieve,
                           modulus=modulus, total=total, negative=sum(x < 0 for x in pins),
                           slab_access=slab.stats['access'], **dict(f.stats)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    ripple = lru_cache(maxsize=262144)(adc)
    with patch.object(reserve, 'adc', ripple), patch.object(arithmetic, 'adc', ripple):
        check()
