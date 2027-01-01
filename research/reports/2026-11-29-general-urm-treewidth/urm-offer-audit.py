"""Check the three proposal destinations against the fixed admission ports.

The schedule, odometer, packet fetch and serial tests come from earlier
audits. Only the bit router and its cost counter are reproduced here.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch

spec = spec_from_file_location("roster", Path(__file__).with_name("urm-roster-audit.py"))
roster = module_from_spec(spec)
spec.loader.exec_module(roster)
code, producer, reader = roster.code, roster.producer, roster.reader


def route(b, skip, m, j, d, bits):
    source = iter(bits)
    full, left, right = [], [], []
    cost = 0
    for count, use_left, use_right in ((b, True, True), (skip, False, False),
                                       (m, True, False), (j, False, True)):
        for _ in range(count):
            cost += 1
            scratch = [[], [], []]
            for _ in range(d):
                bit = next(source)
                cost += 1+3
                for stack in scratch:
                    stack.append(bit)
                    cost += 2
            cost += 1
            for stack, output in zip(scratch, (full, left if use_left else None,
                                                right if use_right else None), strict=True):
                word = deque()
                while stack:
                    word.appendleft(stack.pop())
                    cost += 5
                cost += 1
                if output is not None:
                    output.append(list(word))
        cost += 1
    h = b+skip+m+j
    assert cost == h*(25*d+5)+4 <= 4*code.fixed_price(h, d)+4
    return full, left, right, bytes(source), cost


def arbitrary():
    totals = Counter()
    for b, m, j, d, skip in product(range(3), range(3), range(3), range(4), range(2)):
        if skip and j:
            continue
        h = b+skip+m+j
        if h*d > 10:
            continue
        for tape in product(range(2), repeat=h*d):
            payload = bytes(tape)
            fields = [list(payload[i*d:(i+1)*d]) for i in range(h)]
            full, l, r, rest, cost = route(b, skip, m, j, d, payload+code.SUFFIX)
            assert full == fields and rest == code.SUFFIX
            assert l == fields[:b]+fields[b+skip:b+skip+m]
            assert r == fields[:b]+fields[b+skip+m:]
            totals.update(packets=1, empty=h == 0, zero_width=d == 0, work=cost)
    print("Exhaustive proposal packets", totals)


def check_group(b, states, delivered, cached, setup, totals):
    """Intercept each real packet between marker removal and admission."""
    fetch, circuit = code.fetch_record, code.test_words
    m = len(states[0][1])
    single = len(states) == 1
    j = 0 if single else len(states[1][1])
    pending = []

    def observe(layout, d, tape, stats, kind):
        packet = fetch(layout, d, tape, stats, kind)
        if kind == "raw" and packet is not None:
            assert not pending and packet[0][0] == 1
            pending.append(route(b, int(single), m, j, d, packet[0][1:]))
        return packet

    def screen(d, live, children, words, stats):
        expected, fixed, gates = circuit(d, live, children, words, stats)
        full, left, right, rest, work = pending.pop()
        assert not rest and full == list(words)
        assert left == list(words[:b]+words[b+single:b+single+m])
        assert right == list(words[:b]+words[b+single+m:])
        dense, _ = roster.density(list(zip(live, full, strict=True)), d)
        assert dense == fixed
        ok = dense if single else dense & cached
        sides = [left] if single else [left, right]
        for child, proposed in zip(delivered, sides, strict=True):
            own = child.active+[1]*(len(proposed)-b)
            mask = live[:b]+[1]*(len(proposed)-b)
            side, _ = roster.side(list(zip(mask, own, child.ranks, proposed, strict=True)), d, d)
            ok &= side
        assert ok == expected and work <= 4*gates
        totals.update(packets=1, bits=len(full)*d, work=work, passed=ok,
                      disabled=len(live)-sum(live))
        return ok, fixed, gates

    stats = Counter()
    with patch.object(code, "fetch_record", observe), patch.object(code, "test_words", screen):
        code.sweep(states[0], None if single else states[1], stats)
    assert not pending
    code.check_controls(stats)
    totals.update(groups=1, visits=stats["raw codes"], popped=stats["admitted"])


if __name__ == "__main__":
    arbitrary()
    results = {"add": Counter(), "join": Counter()}
    supplied, meters = ({op: Counter() for op in results} for _ in range(2))
    build = producer.produce

    def client(b, states, delivered, cached, setup):
        key = "add" if len(states) == 1 else "join"
        check_group(b, states, delivered, cached, setup, results[key])

    def audit(tree, b, *args, **kwargs):
        tape, tables = build(tree, b, *args, **kwargs)
        reader.replay(tree, b, tables, supplied, meters, client)
        return tape, tables

    with patch.object(producer, "produce", audit):
        producer.main()
    for kind, counts in results.items():
        assert counts["groups"] == supplied[kind]["groups"]
        assert counts["visits"] == counts["packets"] > counts["passed"] == counts["popped"] > 0
        print(kind, "routed proposals", counts)
