"""Run both arithmetic paths on stacks in every instruction, including skips.

The forward replay supplies the cursors and switches. The sequential interpreter
uses integers to check both arithmetic results, every register and the final pin.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random

spec = spec_from_file_location("forward", Path(__file__).with_name("urm-forward-audit.py"))
forward = module_from_spec(spec)
spec.loader.exec_module(forward)
seq, gate = forward.seq, forward.gate


class Tapes:
    """Each deque has its head on the left. The two counters only observe."""

    def __init__(self):
        self.extra = self.gates = 0

    def reverse(self, xs):
        dst = deque()
        while xs:
            dst.appendleft(xs.popleft())
            self.extra += 5
        self.extra += 1
        return dst

    def drop(self, xs):
        while xs:
            xs.popleft()
            self.extra += 3
        self.extra += 1

    def fork(self, xs, image=lambda last, bit: bit):
        kept, made = deque(), deque()
        while xs:
            x = xs.popleft()
            kept.appendleft(x)
            made.appendleft(image(int(not xs), x))
            self.extra += 8
        self.extra += 1
        return self.reverse(kept), self.reverse(made)

    def add(self, xs, ys, carry=0, left=None, right=None, invert=False):
        scratch = deque()
        while xs:
            x, y = xs.popleft(), ys.popleft()
            if left is not None:
                x &= left
                self.gates += 1
            if right is not None:
                y &= right
                self.gates += 1
            if invert:
                y ^= 1
                self.gates += 1
            p = x ^ y
            scratch.appendleft(p ^ carry)
            carry = (x & y) | (p & carry)
            self.gates += 5
            self.extra += 7
        assert not ys
        self.extra += 1
        return self.reverse(scratch), carry

    def ge(self, xs, ys):
        low, carry = self.add(xs, ys, 1, invert=True)
        self.drop(low)
        return carry

    def choose(self, a, xs, ys):
        scratch = deque()
        while xs:
            x, y = xs.popleft(), ys.popleft()
            scratch.appendleft(y ^ (a & (x ^ y)))
            self.gates += 3
            self.extra += 7
        assert not ys
        self.extra += 1
        return self.reverse(scratch)

    def times(self, xs, ys):
        high = self.reverse(ys)
        base, acc = self.fork(xs, lambda last, bit: 0)
        while high:
            b = high.popleft()
            self.extra += 3
            base, row = self.fork(base)
            twice, _ = self.add(*self.fork(acc))
            acc, _ = self.add(twice, row, right=b)
        self.extra += 1
        self.drop(base)
        return acc

    def scores(self, l, r, xs, ys):
        xs, x = self.fork(xs)
        ys, y = self.fork(ys)
        total, _ = self.add(x, y)
        prod, _ = self.add(*self.fork(total, lambda last, bit: last))
        xs, x = self.fork(xs)
        ys, y = self.fork(ys)
        a = self.ge(x, y)
        xs, x = self.fork(xs)
        ys, y = self.fork(ys)
        b = self.ge(y, x)
        xs, x = self.fork(xs)
        ys, y = self.fork(ys)
        top = self.choose(a, x, y)
        best = self.choose(r, self.choose(l, top, ys), xs)
        return prod, best, a, b

    def residues(self, l, r, a, b, xs, ys):
        xs, x = self.fork(xs)
        ys, y = self.fork(ys)
        prod = self.times(x, y)
        xs, x = self.fork(xs)
        ys, y = self.fork(ys)
        total, _ = self.add(x, y, left=a, right=b)
        return prod, self.choose(r, self.choose(l, total, ys), xs)

    def supply(self, bits):
        tape = deque()
        for bit in reversed(bits):
            tape.appendleft(bit)
            self.extra += 2
        return tape

    def deliver(self, *tapes):
        bits = []
        for tape in tapes:
            while tape:
                bits.append(tape.popleft())
                self.extra += 2
        return bits

    def both(self, left, right, s, k):
        def strips(row):
            assert len(row) == 1+s+k
            return self.supply(row[:1]), self.supply(row[1:1+s]), self.supply(row[1+s:])

        lf, w, x = strips(left)
        rf, v, y = strips(right)
        l, r = lf.popleft(), rf.popleft()
        pf, bf = deque([l & r]), deque([l | r])
        self.extra += 8
        self.gates += 2
        ps, bs, a, b = self.scores(l, r, w, v)
        pc, bc = self.residues(l, r, a, b, x, y)
        return self.deliver(pf, ps, pc), self.deliver(bf, bs, bc)


def multipliers():
    stats = Counter()
    for d, r in product(range(6), repeat=2):
        for x, y in product(range(1 << d), range(1 << r)):
            t = Tapes()
            u, v = deque(gate.wires(d, x)), deque(gate.wires(r, y))
            z = t.times(u, v)
            assert not u and not v
            assert list(z) == gate.wires(d, (x*y) % (1 << d))
            assert t.gates == 11*d*r
            assert t.extra == 60*d*r+21*d+18*r+6
            stats.update(cases=1, unequal=d != r, empty=min(d, r) == 0,
                         wraps=x*y >= 1 << d, gates=t.gates, extra=t.extra)
    print("High-first products", stats)


def fee(s, k):
    return 60*k*k+155*k+260*s+83


def checked(ref, x, y):
    s, k = ref.s, ref.k
    t = Tapes()
    out = t.both(x, y, s, k)
    for alt, bits in enumerate(out):
        assert bits == ref.arithmetic(x, y, alt, 1)
    assert t.gates == 31*s+11*k*k+13*k+2
    assert t.extra == fee(s, k) <= 13*t.gates
    return out, t


def cells():
    stats = Counter()
    for m, s in ((0, 1), (0, 2), (0, 3), (1, 1), (1, 2)):
        ref = seq.Interpreter(m, s, [], 0, Counter())
        rows = [gate.wires(ref.c, i) for i in range(1 << ref.c)]
        for x, y in product(rows, repeat=2):
            (p, b), t = checked(ref, x, y)
            w, v = gate.value(x[1:s+1]), gate.value(y[1:s+1])
            u, z = gate.value(x[s+1:]), gate.value(y[s+1:])
            tie = x[0] and y[0] and w == v
            stats.update(pairs=1, both_disabled=not (x[0] or y[0]),
                         disabled_payload=not p[0] and any(p[1:]),
                         score_wrap=w+v+(1 << (s-1)) >= 1 << s,
                         product_wrap=u*z >= 1 << ref.k, live_ties=tie,
                         tie_wrap=tie and u+z >= 1 << ref.k,
                         live_zero=b[0] and not any(b[1+s:]), gates=t.gates, extra=t.extra)
    assert all(stats.values())
    print("Exhaustive arithmetic pairs", stats)


class Replay(seq.Interpreter):
    """The forward driver requests product, then competition on the same pair."""

    def __init__(self, m, s, tape, r):
        super().__init__(m, s, tape, r, Counter())
        self.oracle = seq.Interpreter(m, s, tape, r, Counter())
        self.pending = None
        self.blocks = self.gates = self.extra = 0

    def arithmetic(self, left, right, alt, lanes):
        assert lanes == 1
        if alt:
            x, y, best = self.pending
            assert (left, right) == (x, y)
            self.pending = None
            return best
        assert self.pending is None
        (prod, best), t = checked(self.oracle, left, right)
        self.pending = left, right, best
        self.blocks += 1
        self.gates += t.gates
        self.extra += t.extra
        return prod

    def run(self, bank, lanes, oracle=None):
        self.answer = self.oracle.run(bank, lanes, oracle)
        return self.answer


def evaluate(m, s, r, code, bank, stats, *, positions=None, return_tapes=False):
    k = (m+1)**2
    c, b = 1+s+k, m*(s+2)
    h = r*r+2*r+(2*r+1)*(c+m)
    ref = Replay(m, s, (code+[0]*h)[:h], r)
    head = Counter()
    program, sockets = forward.Cursor(code), forward.Cursor(bank)
    forward.evaluate(ref, program, sockets, head, positions=positions)
    assert ref.blocks == r and ref.pending is None
    rows = (3*r+1)*m+r*r
    gates = ref.gates+head["blend_gates"]+r  # one skip inversion per block
    assert gates == r*(31*s+11*k*k+13*k+3)+3*c*(rows+2*r)
    assert ref.extra == r*fee(s, k) <= 13*gates
    total = ref.extra+head["extra"]
    assert total == (7*(h+(3*r+1)*b+r*r*c)+(r+1)*c+2*r*c+5*rows
                     +(rows+2*r)*(18*c+4)+r*fee(s, k))
    stats.update(solves=1, blocks=r, empty=r == 0, short_code=len(code) < h,
                 short_bank=len(bank) < b, gates=gates, arithmetic_extra=ref.extra,
                 total_extra=total, reads=head["reads"], writes=head["writes"])
    if return_tapes:
        return ref.answer, list(program.src), list(sockets.src)
    return ref.answer


def replays():
    rng, stats = Random(58197), Counter()
    for m, s, r in product(range(5), (1, 3, 8), range(7)):
        c, b = 1+s+(m+1)**2, m*(s+2)
        h = r*r+2*r+(2*r+1)*(c+m)
        code, bank = rng.choices((0, 1), k=h), rng.choices((0, 1), k=b)
        for tape, data in (([], []), ([0]*h, [1]*b), ([1]*h, [0]*b),
                           (code+[1, 1, 0], bank+[0, 1]),
                           (code[:rng.randrange(h)], bank[:rng.randrange(b+1)])):
            evaluate(m, s, r, tape, data, stats)
    print("Arbitrary program replays", stats)


def assembled():
    """Compare small signed optima and all size fields with direct enumeration."""
    stats = Counter()
    for edges, bags in (([], [()]), ([(0, 1)], [(0, 1)]),
                        ([(0, 1), (2, 3)], [(), (0, 1), (2, 3)]),
                        ([(0, 1), (0, 2), (1, 2)], [range(3)])):
        m, s = len(edges), 6
        n = max((v for bag in bags for v in bag), default=-1)+1
        tree = seq.radix.normalize(n, edges, bags, [None]+[0]*(len(bags)-1))
        width = max(1, max(len(node.bag) for node in tree))
        writer = seq.assembly.Writer(edges, s, Counter())
        writer.compile(tree, seq.radix.fiber.schedule(tree, width), width)
        family = [x for x in seq.radix.slots.core.matchings(edges)
                  if seq.radix.slots.core.unique_matching(edges, x)]
        for weights in ([0]*m, [3, -4, 3][:m]):
            bias = 1 << (s-1)
            bank = [bit for w in weights for bit in (0, 1, *gate.wires(s, bias+w))]
            root = evaluate(m, s, len(writer.events), list(writer.tape), bank, stats)
            scores = [sum(w for w, e in zip(weights, edges, strict=True) if e in x)
                      for x in family]
            top = max(scores)
            mass = sum(1 << ((m+1)*len(x)) for x, w in zip(family, scores, strict=True)
                       if w == top)
            assert root == [1, *gate.wires(s, bias+top), *gate.wires((m+1)**2, mass)]
        stats["trees"] += 1
    print("Assembled program replays", stats)


if __name__ == "__main__":
    multipliers()
    cells()
    replays()
    assembled()
