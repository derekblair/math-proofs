"""Replay both rank screens, including work on disabled positions.

The producer, child representation and slot trials come from the existing
audits. The comparator, counters and numerical oracle below are local.
Copies, turns and summation use the word prices in the Lean drafts.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random
from unittest.mock import patch


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    obj = module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


producer, code, reader = map(load, ("producer", "code", "feed-load"))


def bits(d, x):
    return tuple((x >> i) & 1 for i in range(d))


def number(xs):
    return sum(bit << i for i, bit in enumerate(xs))


def compare(x, y, carry):
    # Carry of x + complement(y) + carry. Charge draining the low word.
    fee = 3
    for a, b in zip(x, y, strict=True):
        u = a ^ (b ^ 1)
        carry = (a & (b ^ 1)) | (u & carry)
        fee += 23
    return carry, fee


def fork(x):
    return tuple(x), 18*len(x)+3


def interpreter(xs, stale, ok):
    live, free = list(reversed(xs)), list(reversed(stale))
    level = {"fetch": 1, "data": 1, "invert": 4, "merge": 3, "collect": 2, "done": 0}
    pc, cost, steps = "fetch", 0, 0
    while pc != "done":
        rank = 4*len(live)+level[pc]
        if pc in ("fetch", "data"):
            if not live:
                cost += 1
                if pc == "data":
                    ok = 0
                pc = "done"
            else:
                bit = live.pop()
                free.append(bit)
                cost += 3
                if pc == "fetch":
                    a, pc = bit, "data"
                else:
                    b, pc = bit, "invert"
        else:
            cost += 1
            if pc == "invert":
                a, pc = a ^ 1, "merge"
            elif pc == "merge":
                c, pc = a | b, "collect"
            else:
                ok, pc = c & ok, "fetch"
        steps += 1
        assert 4*len(live)+level[pc] < rank
        assert len(live)+len(free) == len(xs)+len(stale)
    assert tuple(reversed(free)) == xs[::-1]+stale and not live
    return ok, cost, steps


def check_interpreter():
    counts = Counter()
    for n in range(13):
        for tape in product(range(2), repeat=n):
            for stale in ((), (1, 0, 0)):
                for start in range(2):
                    ok, cost, steps = interpreter(tape, stale, start)
                    expected = start and not n % 2 and all(
                        not a or b for a, b in zip(tape[::2], tape[1::2]))
                    assert ok == expected
                    assert cost == 9*(n//2)+1+3*(n % 2)
                    assert steps == 5*(n//2)+1+n % 2
                    counts.update(cases=1, truncated=n % 2, steps=steps, cost=cost)
    print("Mask interpreter", counts)


def masked(rows):
    tape, work = [], 1
    for enable, result, fee in rows:
        tape.extend((result, enable))
        work += fee+4
    ok = 1
    while tape:
        on, bit = tape.pop(), tape.pop()
        ok &= (on ^ 1) | bit
        work += 9
    return ok, work+1


def target(x, entries):
    tape, work = [], 1
    for enable, source in entries:
        a, p = fork(x)
        b, q = fork(source)
        small, fee = compare(a, b, 0)
        tape.append(enable & small)
        work += p+q+fee+1+2
    port, p = fork(x)
    wide = port+(0,)
    acc = [0]*len(wide)
    work += p+2+10*len(port)+2+18*len(wide)+3
    while tape:
        carry = tape.pop()
        work += 3
        for i, digit in enumerate(acc):
            acc[i], carry = digit ^ carry, digit & carry
        work += 18*len(acc)+3+19*len(acc)+2
    work += 1
    mismatch = 0
    for a, b in zip(acc, wide, strict=True):
        mismatch |= a ^ b
        work += 8
    return mismatch ^ 1, work+3


def density(entries, d):
    ok, cost = masked((e, *target(x, entries)) for e, x in entries)
    h = len(entries)
    assert cost == h*(h*(96*d+57)+54*d+54)+2
    assert cost <= 32*code.fixed_price(h, d)+2
    vals = [number(x) for e, x in entries if e]
    # Arbitrary tests can exceed the counter capacity. Preserve the
    # circuit's wrap in that case. Real proposals satisfy h < 2**d.
    assert ok == all(sum(y < x for y in vals) % (1 << (d+1)) == x for x in vals)
    if h < 2**d:
        assert ok == all(sum(y < x for y in vals) == x for x in vals)
    return ok, cost


def pair(x, y):
    _, l, u, a = x
    _, r, v, b = y
    (m, p), (n, q), (s, i), (t, j) = map(fork, (u, v, a, b))
    before, k = compare(n, m, 1)
    after, h = compare((0,)+t, (0,)+s, 1)
    return 1 ^ after ^ (l & r & before), p+q+i+j+k+h+4+4


def side(slots, w, d):
    ok, cost = masked((x[0], *masked((y[0], *pair(x, y)) for y in slots)) for x in slots)
    n = len(slots)
    assert cost == n*(n*(59*(w+d)+62)+15)+2
    assert cost <= 16*n*(n*(6*(w+d)+13)+3)+2
    live = [(own, number(old), number(new)) for on, own, old, new in slots if on]
    assert ok == all(((p and q and u <= v) == (a <= b))
                     for p, u, a in live for q, v, b in live)
    return ok, cost


def arbitrary():
    rng = Random(19767)
    counts = Counter()
    for d in range(5):
        for w in range(1, 6):
            for n in range(9):
                for _ in range(40):
                    slots = [(rng.randrange(2), rng.randrange(2),
                              bits(w, rng.randrange(2**w)), bits(d, rng.randrange(2**d)))
                             for _ in range(n)]
                    passed, _ = side(slots, w, d)
                    dense, _ = density([(on, x) for on, _, _, x in slots], d)
                    vals = [number(x) for on, _, _, x in slots if on]
                    wrap = any(sum(y < x for y in vals) >= 2**(d+1) for x in vals)
                    counts.update(tests=1, dense=dense, side=passed, empty=int(n == 0),
                                  wrapped=int(wrap), fit=int(n < 2**d))
    print("Independent padded rows", counts)


def screen(b, states, data, cached, setup, totals):
    d = (7*b+1).bit_length()
    join = len(states) == 2
    # Only the reference circuit uses separately re-encoded child words.
    reference_data = [code.parse_child(b, len(s[1]), d, code.write_child(b, d, s))[0]
                      for s in states]
    left = data[0]
    split = len(left.ranks)
    live = left.active+[1]*(split-b+(len(states[1][1]) if join else 1))
    pins = sum(live)
    assert pins < 2**d
    assert join == (cached is not None)

    def restricted(old, positions):
        own = old.active+[1]*(len(positions)-b)
        slots = [(live[j], own[i], old.ranks[i], words[j]) for i, j in enumerate(positions)]
        return side(slots, d, d)

    paid = gates = kept = visits = 0
    reference, out = [], []
    for digits in product(range(pins+1), repeat=pins):
        pending = iter(digits)
        words = [bits(d, next(pending) if on else 0) for on in live]
        ok, fee = density(list(zip(live, words, strict=True)), d)
        a, p = restricted(left, list(range(split)) if join else
                          [i for i in range(split+1) if i != b])
        if join:
            t, q = restricted(data[1], [*range(b), *range(split, len(live))])
            latch = [cached]
            ok &= a & t & latch.pop()
            fee += p+q+5+3
        else:
            ok &= a
            fee += p+1
        expected, _, cost = code.test_words(d, live, reference_data,
                                            [list(x) for x in words], Counter())
        assert ok == expected and fee <= 32*cost
        if expected:
            reference.append(digits)
        if ok:
            out.append(digits)
        paid += fee
        gates += cost
        kept += ok
        visits += 1
    assert visits == (pins+1)**pins and out[::-1] == reference[::-1]
    assert paid+setup <= 224*gates
    totals.update(groups=1, proposals=visits, admitted=kept, rejected=visits-kept,
                  work=paid, gates=gates, setup=setup)
    return visits


if __name__ == "__main__":
    check_interpreter()
    arbitrary()
    totals = {"add": Counter(), "join": Counter()}
    supplied, meters = ({key: Counter() for key in totals} for _ in range(2))
    expected_groups, actual_groups = Counter(), Counter()
    original = producer.trials
    build = producer.produce

    def audit(b, op, states, stats):
        if op[0] not in totals:
            yield from original(b, op, states, stats)
            return
        start = stats["candidate allowance"]
        yield from original(b, op, states, stats)
        visits = stats["candidate allowance"]-start-int(op[0] == "add")
        expected_groups[b, tuple(states), visits] += 1

    def client(b, states, fields, cached, setup):
        group = totals["add" if len(states) == 1 else "join"]
        visits = screen(b, states, fields, cached, setup, group)
        actual_groups[b, tuple(states), visits] += 1

    def audited_build(tree, b, *args, **kwargs):
        tape, tables = build(tree, b, *args, **kwargs)
        reader.replay(tree, b, tables, supplied, meters, client)
        assert expected_groups == actual_groups
        return tape, tables

    with patch.object(producer, "trials", audit), patch.object(producer, "produce", audited_build):
        producer.main()
    assert meters["join"]["work"] == 136129
    for op, counts in totals.items():
        assert counts["admitted"] and counts["rejected"]
        assert counts["setup"] == (supplied[op]["work"] + supplied[op]["dimensions"]
                                   + meters[op]["marker_work"])
        print(op, counts)
