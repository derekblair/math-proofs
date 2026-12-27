"""Replay from inside the last interpolation loop, independently of Lean.

The prefix is priced, not executed. Check the visit from the header,
the remaining unary pops, the private halt and the compiled caller suffix.
"""
import json
from math import factorial
from pathlib import Path

import check_flow as flow
from check_empty_clock import prices
from check_outside_clock import timing
from check_segments import (Segments, census, chains, check_wiring, controllers,
                            core_visits, entry_store, sparse, word)


def rightmost(body):
    """Follow the same sequence branches as Flow.lastEntry."""
    tokens = flow.tokens(body)
    while tokens[-1] == ".seq":
        tokens.pop()
        assert tokens.pop() == "("
        depth = 1
        while depth:
            token = tokens.pop()
            depth += (token == "(") - (token == ")")
        assert tokens.pop() == "(" and tokens.pop(0) == ")"
    return " ".join(reversed(tokens))


def last_loop():
    check_wiring()
    defs = flow.definitions((("Lagrange", "lagrangeFlow Lag.finish Lag.cleanup"),
                             ("PairedRun", "pairedReconstruction")))
    for name, expected in [
        ("pairedInterpolation", "pairedReconstruction prepare"),
        ("pairedReconstruction", "Lagrange.lagrangeFlow lag ( .work .wd ) ( .work .out )"),
        ("lagrangeFlow", "l.finish wd out"),
        ("Lag.finish", "l.cleanup"),
        ("Lag.cleanup", "dropAll ( l .kn )"),
    ]:
        assert rightmost(defs[name][1]) == expected, name
    assert "| u => .work (.lag u)" in flow.source("SweepMount")
    assert "| none => .halt" in flow.source("FlowReplay")
    return flow.program("dropAll", arguments=["lag.kn"])


def private(loop, returned, r):
    """The last empty test costs one step. Only the next label halts."""
    for budget in (0, r, r+1, r+2, r+9):
        m = flow.Machine([], budget)
        m.stacks.update({k: v[::-1] for k, v in returned.items()})
        m.stacks["lag.kn"] = [True]*r
        at_exit = stopped = False
        try:
            m.run(loop)
            at_exit = True
            m.issue((".halt",))
            stopped = True
        except flow.Cutoff:
            pass
        assert at_exit == (budget >= r+1) and stopped == (budget >= r+2)
        assert m.clock == min(budget, r+2)
        expected = dict(returned)
        if budget < r:
            expected["lag.kn"] = [True]*(r-budget)
        assert m.contents() == expected


def controller(loop, body, bits, entry, first, returned, r, last, answer):
    m = flow.Machine(bits, first+1, stop_at_grid=True)
    assert not m.framed(body) and m.observed["pairedInterpolation"] == [first]
    assert m.contents() == entry
    resume(loop, body, returned, r, last, answer)


def resume(loop, body, returned, r, last, answer):
    continuation, = flow.continuations(body, "pairedInterpolation")
    ticks = r+1+last
    for spare in (-1, 0, 7):
        m = flow.Machine([], ticks+spare, stop_at_grid=True)
        m.stacks.update({k: v[::-1] for k, v in returned.items()})
        m.stacks["lag.kn"] = [True]*r
        halted = m.framed((".seq", loop, continuation), start=".body")
        assert not m.observed["pairedInterpolation"] and halted == (spare >= 0)
        assert m.clock == min(m.fuel, ticks)
        if halted:
            assert m.contents() == {".output": flow.digits(answer)}


def paired_schedule(n, edges, price):
    """Check the sharp ordinary budget even when the adaptive run skips all visits."""
    body = controllers()[0]
    assert Segments(n, edges, price.total-1).schedule(body) is None
    answer, last, cuts = Segments(n, edges, price.total).schedule(body)
    assert price.last == last and price.cuts == [(t, j) for t, j, _ in cuts]
    return answer, cuts


def full_predictions():
    if not __debug__:
        raise RuntimeError("enable assertions for interpolation checks")
    loop = last_loop()
    for n, edges in [(2, {(0, 1)}), (4, chains(2, 2))]:
        price = timing(n, edges)
        assert price.core == list(range(n))
        answer, cuts = paired_schedule(n, edges, price)
        visits = core_visits(price.core, edges)
        assert len(cuts) == answer == len(visits)
        assert [(j, acc) for _, j, acc in cuts] == list(zip(visits, range(answer)))
        _, j, acc = cuts[-1]
        order = visits[j]
        pop = census(n, edges, order)
        assert sparse(n, pop) == 1
        returned = entry_store(flow.encode(n, edges), price.core, order, pop, acc)
        returned[".work.out"] = word(n*n+2, 1)
        private(loop, returned, 1)
        resume(loop, controllers()[0], returned, 1, price.last, answer)
        yield (f"FullDrain n {n} outside {price.total} visits {len(cuts)} index {j} "
               f"subtotal {acc} last {price.last} count {answer}.")


def predictions():
    if not __debug__:
        raise RuntimeError("enable assertions for interpolation checks")
    loop = last_loop()
    saved = json.loads(Path(__file__).with_name("clock-predictions.json").read_text())
    rows = [(0, n, prices(n)[0]) for n in range(6)]
    for n, row in zip(range(3, 7), saved["one_edge"], strict=True):
        p = int(row["paired"])
        assert row["n"] == n and int(row["adaptive"]) == p+11
        rows.append((2, n, p))
    for h, n, p in rows:
        edges = {(0, 1)} if h else set()
        a = timing(n, edges)
        (first, index), = a.cuts
        assert index == int(bool(h)) and len(a.core) == h
        bits = flow.encode(n, edges)
        pop = census(n, edges, a.core)
        value = sparse(h, pop)
        answer = factorial(n) // (2 if h else 1)
        assert value * factorial(n-h) == answer
        if not h:
            assert paired_schedule(n, edges, a) == (answer, [(first, index, 0)])
        entry = {k: v for k, v in entry_store(bits, a.core, list(range(h)), pop, 0).items() if v}
        returned = {**entry, ".work.out": word(n*n+2, value)}
        r = 4096 if h else n+49
        private(loop, returned, r)
        paired, adaptive = controllers()
        controller(loop, paired, bits, entry, first, returned, r, a.last, answer)
        if h:
            private(loop, returned, 0)
            b = timing(n, edges, adaptive=True)
            assert b.last == a.last and b.cuts == [(first+11, index)]
            controller(loop, adaptive, bits, entry, first+11, returned, r, b.last, answer)
        prefix = p-(r+1+a.last)
        assert prefix > first
        yield (f"Drain h {h} n {n} entry {first} marks {r} last {a.last} value {value} "
               f"count {answer} prefix {prefix}.")


if __name__ == "__main__":
    for line in predictions():
        print(line)
    for line in full_predictions():
        print(line)
    print("Matched 16 controller suffixes and 16 private halt boundaries. Prefixes remain unexecuted.")
