"""Forward selector sweeps and modular rank accumulation.

The assembled trials reuse the serialized interpreter, replacing just its
sweeps. Each column is one bit per parallel input. Statistics on interpreter
traffic count every input separately. The fixed-width blends stay in the
original gate budget. A separate serial replay below runs both arithmetic
alternatives, all switches, tape returns and scratch release. Only the
arithmetic values are delegated to the old interpreter in that replay.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import chain, product
from pathlib import Path
from random import Random
from unittest.mock import patch


spec = spec_from_file_location("sequential", Path(__file__).with_name("urm-sequential-audit.py"))
seq = module_from_spec(spec)
spec.loader.exec_module(seq)
gate = seq.gate


def scan(data, d, selectors, base, offer, tails):
    """Preserve source and scratch. Consume exactly the selector prefix."""
    source = deque(chain(data, tails[0]))
    saved = list(tails[1])
    flags = deque(chain(selectors, tails[2]))
    held = work = 0
    for _ in range(len(selectors)):
        flag = flags.popleft()
        take = flag & (held ^ 1)
        held |= flag
        work += 5
        row = []
        for _ in range(d):
            bit = source.popleft()
            saved.append(bit)
            work += 4
            row.append(bit)
        cell = offer(row)
        base = cell if take else base
    assert tuple(source) == tails[0] and tuple(flags) == tails[2]
    reads = len(saved)-len(tails[1])
    assert reads == d*len(selectors)
    for _ in range(reads):
        source.appendleft(saved.pop())
        work += 4
    assert tuple(saved) == tails[1] and list(source) == data+list(tails[0])
    assert work == 8*reads+5*len(selectors)
    return base, reads, work


def exhaust():
    stats = Counter()
    endings = list(product(((), (0,), (1, 1, 0)), repeat=3))
    ref = seq.Interpreter(0, 1, [], 0, Counter())
    for k, d in product(range(4), repeat=2):
        for bits in product((0, 1), repeat=k*d+k+d):
            data, flags, base = list(bits[:k*d]), bits[k*d:k*d+k], list(bits[k*d+k:])
            suffixes = endings[stats["cases"] % len(endings)]
            out, reads, work = scan(data, d, flags, base, list, suffixes)
            assert out == ref.sweep(data, d, flags, base, list)
            if any(flags):
                i = flags.index(1)
                assert out == data[i*d:(i+1)*d]
            else:
                assert out == base
            stats.update(cases=1, multi=sum(flags) > 1, empty=k == 0, zero_width=d == 0,
                         reads=reads, work=work)
    assert ref.reads == stats["reads"]
    print("Exhaustive sweeps", stats)


class Forward(seq.Interpreter):
    def sweep(self, data, width, flags, base, offer):
        out, reads, work = scan(data, width, flags, base, offer, ((0, 1), (1, 0, 1), (1, 1)))
        self.reads += reads
        self.rows += len(flags)
        self.bits += reads
        self.work += work
        return out

    def run(self, bank, lanes, oracle=None):
        self.rows = self.bits = self.work = 0
        root = super().run(bank, lanes, oracle)
        r = self.r
        assert self.rows == (3*r+1)*self.m+r*r
        assert self.bits == (3*r+1)*self.bank_size+r*r*self.c
        assert self.work == 8*self.bits+5*self.rows
        assert self.work-self.bits <= 12*self.bits
        self.stats.update(solves=lanes, offers=lanes*self.rows, swept=lanes*self.bits,
                          extra=lanes*(self.work-self.bits))
        return root


def replay():
    stats = Counter()
    with patch.object(seq, "Interpreter", Forward):
        seq.check([], [()], stats)
        seq.check([(0, 1)], [(0, 1)], stats)
        seq.check([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], stats)
        seq.check([(0, 1), (0, 2), (1, 2)], [range(3)], stats)
        seq.check([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)], stats)
        seq.check([(0, 1), (0, 2), (0, 3)], [(0,), (0, 1), (0, 2), (0, 3)], stats)
    assert stats["conditioned calls"] and stats["round trips"]
    print("Assembled sweeps", stats)

    rng, raw = Random(57197), Counter()
    for m, s, r in product(range(5), (1, 4, 9), range(10)):
        c = 1+s+(m+1)**2
        u = r*r+2*r+(2*r+1)*(c+m)
        batch = [rng.choices((0, 1), k=m*(2+s)) for _ in range(8)]
        for tape in ([0]*u, [1]*u, rng.choices((0, 1), k=u)):
            Forward(m, s, tape, r, raw).compare(batch)
    print("Arbitrary tapes", raw)


def offsets():
    """Exhaust triples of masked terms, including carries and nonzero seeds."""
    stats = Counter()
    for d in range(1, 5):
        mod = 1 << d
        terms = list(product((0, 1), range(mod)))
        for n in range(4):
            for xs in product(terms, repeat=n):
                seed = stats["cases"] % mod
                g = gate.Gates()
                value = gate.wires(d, seed)
                for take, word in xs:
                    value, _ = g.ripple(g.mask(take, gate.wires(d, word)), value)
                assert g.count == 6*d*n
                suffix = 0
                for take, word in reversed(xs):
                    suffix = (take*word+suffix) % mod
                total = seed+sum(take*word for take, word in xs)
                assert gate.value(value) == (seed+suffix) % mod == total % mod
                stats.update(cases=1, wraps=total >= mod, nonzero=seed != 0, gates=g.count)
    assert stats["wraps"] and stats["nonzero"]
    print("Rank offsets", stats)


def mix(a, x, y, stats):
    """Supply ordered ports, mix into scratch, reverse and deliver."""
    left, right, scratch, output = deque(), deque(), [], deque()
    extra, gates = 2, 0
    for u, v in zip(reversed(x), reversed(y), strict=True):
        left.appendleft(u)
        right.appendleft(v)
        extra += 4
    while left:
        u, v = left.popleft(), right.popleft()
        scratch.append(v ^ (a & (u ^ v)))
        gates += 3
        extra += 7
    extra += 1
    while scratch:
        output.appendleft(scratch.pop())
        extra += 5
    extra += 1
    bits = []
    for _ in range(len(x)):
        bits.append(output.popleft())
        extra += 2
    assert not right and not output and bits == (x if a else y)
    assert gates == 3*len(x) and extra == 18*len(x)+4
    stats.update(switches=1, blend_gates=gates, switch_extra=extra)
    return bits


def switches():
    stats = Counter()
    for d in range(8):
        words = [gate.wires(d, i) for i in range(1 << d)]
        for args in product((0, 1), words, words):
            mix(*args, stats)
    print("Serial switches", stats)


class Cursor:
    """Short inputs spend the nominal allowance but only save genuine bits."""
    def __init__(self, bits):
        self.src, self.saved = deque(bits), []
        self.extra = 0

    def draw(self, d):
        out = []
        for _ in range(d):
            if self.src:
                self.saved.append(self.src.popleft())
                out.append(self.saved[-1])
            else:
                out.append(0)
            self.extra += 3
        return out

    def rewind(self, d):
        for _ in range(d):
            if self.saved:
                self.src.appendleft(self.saved.pop())
            self.extra += 4
        assert not self.saved

    def write(self, bits):
        for x in reversed(bits):
            self.src.appendleft(x)
            self.extra += 1

    def release(self, d):
        for _ in range(d):
            self.src.popleft()
            self.extra += 2
        assert not self.src and not self.saved


def evaluate(ref, tape, bank, stats, *, positions=None):
    """Step both tapes and the register store. Retain a trace only as oracle data."""
    c, m, s, r = ref.c, ref.m, ref.s, ref.r
    b, h = ref.bank_size, len(ref.tape)
    meter, trace = Counter(), []
    start_code, start_bank = list(tape.src), list(bank.src)
    start = tape.extra+bank.extra
    stack, output = Cursor([]), Cursor([])

    def pick(src, width, flags, base, offer):
        before = list(src.src)
        held = 0
        for a in flags:
            cell = offer(src.draw(width))
            base = mix(a & (1 ^ held), cell, base, meter)
            held |= a
            meter["selector"] += 5
        src.rewind(width*len(flags))
        assert list(src.src) == before
        return base

    def pin(j):
        base, edges, regs = tape.draw(c), tape.draw(m), tape.draw(j)
        edge = pick(bank, s+2, edges, base, lambda x: x[1:]+base[s+1:])
        return pick(stack, c, regs, edge, list), base, edges

    for j in (range(r) if positions is None else positions):
        skip, alt = tape.draw(2)
        left, base, edges = pin(j)
        right = pin(j)[0]
        mul = ref.arithmetic(left, right, 0, 1)
        best = ref.arithmetic(left, right, 1, 1)
        value = mix(alt, best, mul, meter)
        by = pick(bank, s+2, edges, base, lambda x: [x[0], *base[1:]])
        by[0] ^= 1
        cell = mix(skip, by, value, meter)
        stack.write(cell)
        trace.append(cell)
    output.write(pin(r)[0])
    trace.append(list(output.src))
    assert list(tape.src) == start_code[h:]
    tape.rewind(h)
    stack.release(c*r)
    assert list(tape.src) == start_code and list(bank.src) == start_bank
    assert not tape.saved and not bank.saved
    padded = (start_bank+[0]*b)[:b]
    assert ref.run(padded, 1, trace.__getitem__) == trace[-1]

    rows, swept = (3*r+1)*m+r*r, (3*r+1)*b+r*r*c
    reads, writes = ref.costs(0)
    assert reads == h+swept and writes == (r+1)*c
    assert meter["switches"] == rows+2*r
    assert meter["selector"] == 5*rows
    extra = tape.extra+bank.extra-start+stack.extra+output.extra
    extra += meter["switch_extra"]+meter["selector"]
    assert extra == 7*reads+writes+2*r*c+5*rows+(rows+2*r)*(18*c+4)
    assert extra <= 12*reads+3*writes+8*meter["blend_gates"]
    stats.update(meter)
    stats.update(solves=1, registers=r, reads=reads, writes=writes, extra=extra,
                 short_code=len(start_code) < h, short_bank=len(start_bank) < b)


def serial():
    rng, stats = Random(571980), Counter()
    for m, s, r in product(range(4), (1, 3, 7), range(7)):
        c, b = 1+s+(m+1)**2, m*(s+2)
        h = r*r+2*r+(2*r+1)*(c+m)
        for code in ([0]*h, [1]*h, rng.choices((0, 1), k=h)):
            raw = rng.choices((0, 1), k=b)
            ref = seq.Interpreter(m, s, code, r, Counter())
            tape, bank = Cursor(code+[1, 0, 1]), Cursor(raw+[0, 1])
            evaluate(ref, tape, bank, stats)

            # First rewind the original bank. Then replay the same program on
            # a conditioned copy and discard all its bits after the solve.
            start = bank.extra
            bits = bank.draw(b)
            bank.rewind(b)
            assert list(bank.src) == raw+[0, 1]
            q, d = rng.choices((0, 1), k=m), rng.choices((0, 1), k=m)
            for i in range(m):
                bits[i*(s+2)] |= q[i]
                bits[i*(s+2)+1] &= d[i]
            trial = Cursor([])
            trial.write(bits)
            charge = bank.extra-start+trial.extra
            evaluate(ref, tape, trial, stats)
            before = trial.extra
            trial.release(b)
            charge += trial.extra-before
            assert charge == 10*b
            stats.update(queries=1, bank_extra=charge)

        # Compare the totalized read on a truncated input with an explicitly
        # zero-padded reference. Padding must disappear on return.
        cut = rng.randrange(h)
        ref = seq.Interpreter(m, s, code[:cut]+[0]*(h-cut), r, Counter())
        evaluate(ref, Cursor(code[:cut]), Cursor(raw[:b//2]), stats)
    print("Serial program replay", stats)


if __name__ == "__main__":
    exhaust()
    offsets()
    switches()
    serial()
    replay()
