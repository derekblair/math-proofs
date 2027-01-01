"""Run with python3 -B. Check the three-phase collision producer.

Store the path digits, pending and completed rows, and postfix successor
links in one dirty bit interval. Count the actual field transfers. Compare
ordered products against the recursive oracle and whole signed tapes
against the recursive caller. The independent callee is supplied.
"""
from collections import Counter
from math import factorial
from random import Random

from check_archive import c
from check_cut_bank_pulses import UP, DOWN, oracle, pulse
from check_cut_build import Tape
from check_cut_link import compile_caller, link
from check_cut_number import Layout
from check_cut_padding import independent, padded
from check_cut_quotient import reference
from check_cut_records import dirty


class Workspace:
    def __init__(self, p, rng):
        self.p, self.v = p, p.bit_length()
        self.links = max(0, 2*p-2)
        self.w = self.links.bit_length()
        self.base = rng.randrange(1, 16)
        self.first = self.base+p*self.v
        self.end = self.first+(2*p+self.links)*self.w
        self.data = dirty(rng, self.end+13)
        self.guard = self.data[:self.base], self.data[self.end:]
        self.accesses = self.digits = self.bits = self.merges = 0
        self.next_accesses = 0

    def io(self, pos, width, value):
        assert self.base <= pos <= pos+width <= self.end
        self.bits += width
        if value is None:
            x = 0
            for i in range(width):
                x |= self.data[pos+i] << i
            return x
        assert 0 <= value < 1 << width
        for i in range(width):
            self.data[pos+i] = value >> i & 1

    def digit(self, i, value=None):
        assert 0 <= i < self.p
        self.digits += 1
        return self.io(self.base+i*self.v, self.v, value)

    def field(self, i, value=None):
        assert 0 <= i < 2*self.p+self.links
        self.accesses += 1
        self.next_accesses += i >= 2*self.p
        return self.io(self.first+i*self.w, self.w, value)

    def replay(self):
        """Use endpoint pairs for pending suffix and completed prefix."""
        p, k, start = self.p, 0, self.accesses
        for i in range(p):
            self.field(2*i, i)
            self.field(2*i+1, i)
        for i in range(p):
            d = self.digit(i)
            x, y = self.field(2*i), self.field(2*i+1)
            assert 0 <= d <= p-i-1 and 0 <= k <= i
            if d == p-i-1:
                self.field(2*k, x)
                self.field(2*k+1, y)
                k += 1
            else:
                t = i+1+d
                u, v = self.field(2*t), self.field(2*t+1)
                fresh = p+i-k
                assert y < fresh and v < fresh <= self.links
                self.field(2*p+y, u)
                self.field(2*p+v, fresh)
                self.field(2*t, x)
                self.field(2*t+1, fresh)
        assert k > 0 or p == 0
        self.merges += p-k
        assert self.accesses-start == 6*p+4*(p-k)
        return k

    def postfix(self, i):
        """Read one list from head through tail. No final link is read."""
        p = self.p
        x, end = self.field(2*i), self.field(2*i+1)
        for _ in range(2*p-1):
            yield x if x < p else '*'
            if x == end:
                return
            x = self.field(2*p+x)
        raise AssertionError("nonterminating product")

    def emit(self, i, n, x, dst):
        """Use only a destination cursor, including for right-deep products."""
        j = dst
        for t in self.postfix(i):
            if t == '*':
                assert j >= dst+2
                j -= 1
                yield 'mul', j-1, j-1, j
            else:
                yield 'const', j, 1, None
                yield 'mul', j, j, (t+2)*n+x
                j += 1
        assert j == dst+1


def counts(p, scans):
    """All paths, counted independently by the number of choices per level."""
    leaves = factorial(p)
    internal = sum(leaves//factorial(i) for i in range(1, p+1))
    edges = internal+leaves-1
    merges = sum(leaves-leaves//i for i in range(1, p+1))
    digits = 2*edges+p*leaves
    endpoints = 6*p*leaves+2*merges+2*scans*(p*leaves-merges)
    links = 2*(scans+1)*merges
    return edges, merges, digits, endpoints, links


def machine(p, base, rng, stats, invoke, scans):
    space = Workspace(p, rng)
    phase, j, d = 'enter', p, 0
    ticks = calls = reads = writes = 0
    while phase != 'back' or j != p:
        assert 0 <= j <= p
        ticks += 1
        if phase == 'enter':
            if j:
                space.digit(p-j, j-1)
                writes += 1
                j -= 1
            else:
                calls += 1
                k = space.replay()
                start = space.accesses
                yield from invoke(space, k)
                assert space.accesses-start == 2*p*scans
                phase = 'back'
        elif phase == 'back':
            d = space.digit(p-1-j)
            assert d <= j
            reads += 1
            if d == j:
                yield UP
                yield 'const', base, 0, None
            else:
                yield DOWN
                yield 'add', base, base, base+1
            phase = 'resume'
        elif d:
            space.digit(p-1-j, d-1)
            writes += 1
            yield UP
            phase = 'enter'
        else:
            yield 'const', base+1, -1, None
            yield 'mul', base, base, base+1
            yield DOWN
            yield 'add', base, base, base+1
            j += 1
            phase = 'back'

    edges, merges, digits, endpoints, links = counts(p, scans)
    assert ticks == 3*edges+1 and reads == writes == edges and calls == factorial(p)
    assert space.digits == digits and space.merges == merges
    assert space.next_accesses == links and space.accesses-links == endpoints
    assert space.accesses == (6+2*scans)*p*calls+4*space.merges
    assert space.bits == space.digits*space.v+space.accesses*space.w
    assert space.guard == (space.data[:space.base], space.data[space.end:])
    stats.update(cases=1, ticks=ticks, calls=calls, edges=edges, digits=space.digits,
                 fields=space.accesses, bits=space.bits, merges=merges,
                 endpoints=endpoints, successors=links)
    stats['peak'] = max(stats['peak'], space.end-space.base)


def compare(actual, expected, stats):
    for x, y in zip(actual, expected, strict=True):
        assert x == y
        stats['events'] += 1


def control(rng, stats):
    def flatten(t):
        if isinstance(t, int):
            yield t
        else:
            yield from flatten(t[0])
            yield from flatten(t[1])
            yield '*'

    def direct(done):
        yield 'call'
        for t in done:
            yield from flatten(t)
            yield 'stop'

    def invoke(space, k):
        yield 'call'
        for i in range(k):
            yield from space.postfix(i)
            yield 'stop'

    for p in range(9):
        compare(machine(p, 0, rng, stats, invoke, 1),
                oracle(list(range(p)), [], direct, 0), stats)


def boundaries(rng, stats):
    for p in sorted({2**b+delta for b in range(9) for delta in (-1, 0, 1)}):
        space = Workspace(p, rng)
        for rule in ('last', 'first', 'free', 'mixed'):
            done, todo = [], list(range(p))
            for i in range(p):
                x = todo.pop(0)
                j = len(todo)
                d = {'first': 0, 'last': max(j-1, 0), 'free': j, 'mixed': rng.randrange(j+1)}[rule]
                space.digit(i, d)
                if d == j:
                    done.append(x)
                else:
                    todo[d] = x, todo[d]
            k = space.replay()
            assert k == len(done)
            start = space.accesses
            for i, t in enumerate(done):
                ref = Tape()

                def expr(s):
                    if isinstance(s, int):
                        return 'leaf', 2+s
                    return 'mul', expr(s[0]), expr(s[1])

                ref.emit(expr(t), p+2)
                def target():
                    for op, dest, src in zip(ref.ops, ref.dst, ref.src, strict=True):
                        yield ('mul', dest, dest, src) if op else ('const', dest, src, None)
                compare(space.emit(i, 1, 0, p+2), target(), stats)
            assert space.accesses-start == 2*p
            assert space.guard == (space.data[:space.base], space.data[space.end:])
            stats['paths'] += 1
        stats['peak'] = max(stats['peak'], space.end-space.base)


def signed(rng, stats):
    for p in (3, 4, 5):
        n, aux = p+2, Counter()
        raw = [[v for v in range(n) if v != x and (x+v) % 4] for x in range(n)]
        raw[0] += [1, 1]
        ext, anchor = padded(raw, list(reversed(range(n))), p, aux)
        ref = compile_caller(ext, anchor, p, aux)
        src = independent(ext, p)
        last = (1 << c(max(src.dst)+2))-1
        s = (p+2)*n
        for op in [(0, last, 1), (2, last, 2*s), (0, 2*s, 1), (2, 2*s, last), (0, 0, -1)]:
            src.put(*op)
        local = Layout(2*n, p, last-2*s)
        suffix, _ = link(local, src, aux)

        def invoke(space, k):
            for i in range(local.size):
                role, x = divmod(i, 2*n)
                j = s+1+i
                if role >= p+2:
                    yield 'const', j, 0, None
                elif role >= k+2:
                    yield 'const', j, int(x == anchor), None
                elif x >= n:
                    yield 'const', j, 0, None
                elif role < 2:
                    yield 'const', j, 1, None
                    yield 'mul', j, j, n*role+x
                else:
                    yield from space.emit(role-2, n, x, j)
            for op, j, x in suffix:
                if op:
                    yield ('add' if op == 1 else 'mul'), s+j, s+j, s+x
                else:
                    yield 'const', s+j, x, None

        out = Tape()

        def send(op, j, x, y):
            assert op == 'const' or j == x
            out.put({'const': 0, 'add': 1, 'mul': 2}[op], j, x if op == 'const' else y)

        size = 2*local.size+3*2**p
        for j in range(p):
            size = (j+1)*size+2
        pulse(machine(p, s, rng, stats, invoke, n), Layout(n, p, size-1), send, aux,
              max(size, len(ref.ops)))
        assert (out.ops, out.dst, out.src) == (ref.ops, ref.dst, ref.src)
        stats['gates'] += len(out.ops)
        for _ in range(3):
            rows = [[rng.randrange(-2, 3) for _ in range(n)] for _ in range(p+2)]
            value, grad, pins = reference(raw, rows, aux)
            weights = sum(rows, [])
            for q in (3, 17, 101):
                z, adj = out.run(weights, q)
                assert z == value % q and adj == [x % q for x in grad]
                assert [x*y % q for x, y in zip(weights, adj, strict=True)] == [x % q for x in pins]
                stats.update(rounds=1, pins=len(adj), nonzero=bool(z))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = Random(182547)
    for check in (control, boundaries, signed):
        result = Counter()
        check(rng, result)
        print(check.__name__, ' '.join(f'{k}={result[k]}' for k in sorted(result)), flush=True)
