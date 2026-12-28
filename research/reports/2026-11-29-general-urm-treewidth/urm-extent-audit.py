"""Infer the instruction count from unary dimensions and a complete tape.

No step count or input length enters the scan. Compare against integer
inversion on arbitrary lengths and the assembler's own instruction events
on generated programs. An exact length alone says nothing about the bits.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from random import Random
from unittest.mock import patch


spec = spec_from_file_location("assembly", Path(__file__).with_name("urm-assembly-audit.py"))
assembly = module_from_spec(spec)
spec.loader.exec_module(assembly)


def spread(source, target):
    kept = bytearray()
    work = 1
    while source:
        mark = source.pop()
        kept.append(mark)
        target.append(mark)
        work += 7
    return kept, work


def discard(source):
    work = 1
    while source:
        source.pop()
        work += 3
    return work


def initial(ns, ms):
    outer = bytearray()
    inner, work = spread(ms, outer)
    outer.append(1)
    ns.append(1)
    work += 4
    while outer:
        outer.pop()
        inner, fee = spread(inner, ns)
        ns.extend((1, 1))
        work += 3+fee+4
    work += 1+discard(inner)
    clock = bytearray()
    pin, fee = spread(ns, clock)
    return pin, clock, work+fee


def measure(ns, ms, program):
    pin, clock, seed = initial(ns, ms)
    steps, saved = bytearray(), bytearray()
    work = seed
    for bit in program:
        if clock:
            clock.pop()
            work += 8
        else:
            # This bit starts the next interval. Two copies of pin and
            # two more positions remain after it has been consumed.
            for _ in range(2):
                pin, fee = spread(pin, clock)
                work += fee
            clock.extend((1, 1))
            pin.append(1)
            steps.append(1)
            work += 14
        saved.append(bit)
    work += 1+discard(pin)
    restored = bytearray()
    while saved:
        restored.append(saved.pop())
        work += 5
    return steps, clock, restored, seed, work+1


def length(p, r):
    return r*r+2*r+(2*r+1)*p


def check(n, m, tape, stats):
    ns, ms = bytearray([1])*n, bytearray([1])*m
    steps, clock, restored, seed, work = measure(ns, ms, tape)
    assert not ns and not ms
    assert restored[::-1] == tape
    p = n+1+(m+1)*(m+2)
    assert seed == (7*m+1+4+(m+1)*(7*m+8)+1+3*m+1+7*p+1) <= 16*p
    size = len(tape)
    # length(p,r) + p(p+1) is one below (p+r+1)^2.
    r = isqrt(size+p*(p+1))-p
    assert size <= length(p, r) and (not r or length(p, r-1) < size)
    assert steps == b"\1"*r and clock == b"\1"*(length(p, r)-size)
    surcharge = r*(14*p+8)+7*r*(r-1)
    assert work == seed+8*size+surcharge+1+3*(p+r)+1+5*size+1
    stats.update(cases=1, bits=size, exact=not clock, partial=bool(clock),
                 empty=not tape, work=work)
    if not clock:
        assert surcharge <= 7*(size-p)
        assert work <= 39*size+3 <= 64*size+16
        stats.update(exact_steps=r, exact_work=work, exact_limit=39*size+3)
    return len(steps), len(clock)


def boundaries():
    small = Counter()
    for size in range(13):
        for tape in product((0, 1), repeat=size):
            check(0, 0, bytes(tape), small)
    assert small["exact"] == (1 << 3)+(1 << 12)
    print("All tapes through twelve bits at n=m=0", small)

    rng, stats = Random(591970), Counter()
    for n, m, r in product((0, 1, 7, 16, 33), (0, 1, 2, 7, 8, 15, 16),
                           (*range(10), 15, 16, 17, 31, 32, 33, 64)):
        # Sum actual instruction fields and the final pin separately.
        p = 1+(n+1)+(m+1)**2+m
        size = sum(2+2*(p+j) for j in range(r))+p+r
        tape = bytes(rng.getrandbits(1) for _ in range(size))
        exact = check(n, m, tape, stats)
        short = check(n, m, tape[:-1], stats)
        long = check(n, m, tape+b"\1", stats)
        assert (exact, short, long) == ((r, 0), (r, 1), (r+1, 2*(p+r)+2))
    assert stats["partial"] == 2*stats["exact"]
    print("Exact lengths and both adjacent lengths", stats)


def assembled():
    stats = Counter()

    def case(edges, bags):
        q = max((v for bag in bags for v in bag), default=-1)+1
        tree = assembly.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
        width = max(1, max(len(node.bag) for node in tree))
        m = len(edges)
        n = max(m.bit_length(), 1)+7
        writer = assembly.Writer(edges, n+1, Counter())
        writer.compile(tree, assembly.radix.fiber.schedule(tree, width), width)
        expected = len(writer.events)
        result = check(n, m, writer.tape, stats)
        assert result == (expected, 0)
        stats.update(nodes=len(tree), joins=sum(len(node.children) == 2 for node in tree),
                     no_instructions=expected == 0)

    case([], [()])
    pairs = list(combinations(range(3), 2))
    for mask in range(1 << len(pairs)):
        case([e for i, e in enumerate(pairs) if mask >> i & 1], [range(3)])
    case([(0, 1), (0, 2), (0, 3)], [range(4)])
    case([(0, 1), (2, 3)], [(), (0, 1), (2, 3)])
    case([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)])
    case([(0, 1), (0, 2), (0, 3)], [(0,), (0, 1), (0, 2), (0, 3)])
    assert stats["exact"] == 13 and stats["no_instructions"] and stats["joins"]
    print("Programs from the right-fold assembler", stats)


def walks():
    """Feed restored code and the returned unary tape to every query."""
    spec = spec_from_file_location("index", Path(__file__).with_name("urm-serial-index-audit.py"))
    index = module_from_spec(spec)
    spec.loader.exec_module(index)
    evaluate, walk, changed = index.serial.evaluate, index.walk, index.changed
    cursor = index.serial.forward.Cursor
    totals = Counter()
    current, clock, restored, sockets = None, None, None, None
    choices = bytearray()

    def solve(m, s, expected, program, bank, stats):
        nonlocal current, clock, restored, sockets
        if current is not stats:
            assert not stats["solves"] and not choices
            current = stats
            edges, split = spread(bytearray([1])*m, choices)
            clock, pending, saved, _, work = measure(bytearray([1])*(s-1), edges, program)
            restored = list(reversed(saved))
            assert not pending and restored == program
            assert work <= 39*len(program)+3
            totals.update(walks=1, recovery=work, split=split)
            stats.update(split=split, recovery=work)
        assert len(clock) == expected and restored == program
        before = totals["tick"]

        def positions():
            nonlocal clock
            past = bytearray()
            while clock:
                mark = clock.pop()
                assert mark == 1
                totals["tick"] += 5
                yield len(past)
                past.append(1)
            totals["tick"] += 1
            clock = past

        result, restored, back = evaluate(m, s, len(clock), restored, bank, stats,
                                          positions=positions(), return_tapes=True)
        assert restored == program and back == bank
        if stats["solves"] == 1:
            sockets = back
        else:
            release = cursor(back)
            release.release(m*(s+2))
        assert clock == b"\1"*expected
        assert totals["tick"]-before == 5*expected+1
        stats.update(tick=totals["tick"]-before)
        totals.update(solves=1, steps=expected)
        return result

    def condition(s, raw, q, d, stats):
        nonlocal sockets
        assert current is stats and sockets == raw
        src = cursor(sockets)
        width = len(q)*(s+2)
        conditioned = changed(s, src.draw(width), q, d, stats)
        src.rewind(width)
        sockets = list(src.src)
        assert sockets == raw
        return conditioned

    def decide(q, d, rank, value, probe, stats):
        assert current is stats
        m = len(q)

        def positions():
            i = 0
            while choices:
                mark = choices.pop()
                assert mark == 1
                stats["pops"] += 3
                yield i
                i += 1
            stats["pops"] += 1

        result = walk(q, d, rank, value, probe, stats, positions=positions())
        r = len(clock)
        extra = stats["split"]+stats["recovery"]+stats["tick"]+stats["pops"]
        assert extra == stats["recovery"]+(m+1)*(5*r+1)+10*m+2
        assert extra <= 39*(len(restored)+(m+1)*(r+2))+3
        totals.update(pops=stats["pops"], increment=extra)
        return result

    with (patch.object(index.serial, "evaluate", solve),
          patch.object(index, "walk", decide), patch.object(index, "changed", condition)):
        index.routed()
    assert totals["walks"] == 68 and totals["solves"] == 196
    print("Recovered clocks in both directions", totals)


if __name__ == "__main__":
    boundaries()
    assembled()
    walks()
