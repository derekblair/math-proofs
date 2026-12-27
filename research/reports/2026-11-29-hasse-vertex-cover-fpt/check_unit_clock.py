"""Predict the original rootFlow clock when each type occurs at most once.

The input point must be positive, and the words must be wide enough for
the actual run. Nonnegative samples and shifts that never increase a
target keep every closing division on its nonnegative branch. No cell of
a successor level is executed. This script does not simulate rootFlow.
"""
import json
from functools import lru_cache
from itertools import product
from math import comb
from os.path import commonprefix
from pathlib import Path

import check_flow as flow
from check_bank_profile import charges, closing, literal, profile, residual_cap
from check_grid import grid_interval
from check_grid_setup import accept_ticks
from check_interpolation import dimensions
from check_lagrange import cost as source_cost, positive, reader
from check_production import components
from check_segments import compare, unary_list


cost = lru_cache(maxsize=256)(source_cost)


def transfer(xs):
    """times applied to transferRun on the indicated prefix."""
    return sum(2*x+3 for x in xs) + 2*len(xs)+2


def slot_ticks(m, k):
    """Dispatch one slot, save, bump, then restore. Price the child
    including tagCall, rewind and deposit in the recursion itself.
    """
    length = sum(m)+len(m)
    peek = 2*k+3
    save = 3*length+3 + (2*transfer(m[:k])+1+k+1)
    restore = length+2 + 2*transfer(m)
    return 1+peek+save+restore


@lru_cache(None)
def offsets(M, r):
    """Return the control clocks for filling and discarding a bank.
    The two traversals differ in when they check the wrap flag.
    """
    start = 2*r+2 + r*(2*M+4)+1
    control = start + (r*M+r+1)
    kept = []
    for ds in product(range(M, -1, -1), repeat=r):
        a = ds[::-1]
        s = sum(a)
        test = 2*(s+r)+2 + 3*min(s, M)+3 + s+1
        zeros = next((i for i, d in enumerate(a) if d), r)
        advance = 2*zeros+1 + 1+(zeros == r) + zeros*(2*M+4)+1
        control += test + 1 + advance
        if s <= M:
            kept.append(a)
    assert len(kept) == comb(M+r, r)
    # One running test per accepted tuple in resumeOffset, one per
    # tuple plus a final exit in the ordinary bankSweep.
    return control+len(kept), control+(M+1)**r+1, tuple(kept)


@lru_cache(None)
def entry(h, W, q, r):
    return (accept_ticks(W-1, h, q, r) + cost("powCost", W-1, q, r)
            + 7*W+7+cost("mulCost", W) + 8*W+8)


def multiplicity(W, m, q):
    x = m[q]
    nth = 2*transfer(m[:q]) + 2*x+3
    return nth + (x*(9*W+10)+x+7*(W-1)+16) + x+1


@lru_cache(None)
def dot(h, W, m, r):
    """Use actual slot indices, multiplicities and acceptance branches."""
    M, w = len(m), W-1
    ticks = (3*W+2) + (2*M+2) + (2*W+2)
    for q in range(M):
        ticks += (entry(h, W, q, r) + multiplicity(W, m, q) + 2*cost("productCost", W)
                  + cost("originCost", w, q) + 8*W+8 + 2*W+2)
    return ticks


def finish_ticks(h, W, m, p, levels, successor):
    M, r, w = len(m), len(p), W-1
    _, discard, shifts = offsets(M, r)
    ticks = cost("prepareLevelTicks", w, levels) + 1
    ticks += sum(successor(h, W, m, p, i) for i in range(levels))
    ticks += dot(h, W, m, r) + (7*w+13)
    ticks += 11*(w+2) + cost("Div.ticks", W, W) + (2*W+2)
    ticks += levels+1 + discard + len(shifts)*cost("discardCost", M, W) + (3*W+2)
    return ticks


def route(h, W, pop, mult, successor):
    """Visit children with full multiplicities. Cache a cost, never
    reduce the number of copies charged to the original machine.
    """
    M = len(mult)
    assert 0 < M <= 2*h+2 and len(pop) <= h+(h+1)**2 and W >= 2
    assert all(x > 0 for x in mult)
    w = W-1

    @lru_cache(None)
    def visit(p, m, root=False):
        # Root childRoute uses a bare marker and a search loop. Children
        # use a two-bit tag and two tests per descent in returnLoop.
        ticks = 1 if root else 2
        while p:
            x, p = p[-1], p[:-1]
            ticks += (1 if root else 2) + (4*w+10) + (8*w+15 if x < 0 else 14*w+27)
            ticks += 4*w+9  # rewind this coordinate on the way back
            if x < 0:
                ticks += 3*W+2
                break
            if x:
                ticks += finish(p, m, x-1)
                if root:
                    ticks += 1  # returnLoop exits after the top bank
                break
        else:
            ticks += (1 if root else 2) + 1 + (3*w+7)
        # Search exit and marker, or marker, three return tests and deposit.
        return ticks + (2 if root else 1+3+(4*W+3))

    def finish(p, m, levels):
        r = len(p)
        fill, _, shifts = offsets(M, r)
        ticks = visit(p, m) + fill
        for a in shifts:
            q = tuple(x-y for x, y in zip(p, a))
            ticks += 2*cost("shiftCost", w, r, sum(a)) + (2*(sum(a)+r)+2) + 2*transfer(a)
            ticks += 1 + (2*M+2) + 1  # startSlots and the final dispatch
            for k in reversed(range(M)):
                bumped = m[:k]+(m[k]+1,)+m[k+1:]
                ticks += slot_ticks(m, k) + visit(q, bumped)
        return ticks + finish_ticks(h, W, m, p, levels, successor)

    result = visit(pop, mult, True)
    visit.cache_clear()
    return result


def root(h, W, pop, successor):
    """The actual census starts at unit multiplicities with a full alphabet."""
    assert h > 0 and len(pop) == h+(h+1)**2 and all(x >= 0 for x in pop)
    return 16*W+14 + route(h, W, pop, (1,)*(2*h+2), successor)


def unit_root(h, W, pop):
    assert all(x in (0, 1) for x in pop)

    def unreachable(*_):
        raise AssertionError("unexpected repeated target")

    return root(h, W, pop, unreachable)


def check_controls():
    """Run the small unary pieces on actual Boolean stacks."""
    def run(program, initial):
        machine = flow.Machine([], 100000)
        machine.stacks.update({key: value[::-1] for key, value in initial.items()})
        machine.run(program)
        return machine.clock, machine.contents()

    table = flow.definitions({"OffsetSweep": "sumCode digitSum degreeTest bounded offsetSweep"})
    local = {k: table[k] for k in ("sumCode", "digitSum", "degreeTest", "bounded", "offsetSweep")}
    args, code, _ = local["sumCode"]
    local["sumCode"] = args, code, True
    args, code, _ = local["degreeTest"]
    assert "(fun o => o != .gt)" in code
    local["degreeTest"] = args, code.replace("(fun o => o != .gt)", "(· != .gt)"), False
    scan = flow.program("offsetSweep", local_defs=local,
                        arguments=(*"DEBTFSPQR", (".nop",)))
    start = flow.program("start", arguments=tuple("DEBTA"))
    clear = flow.program("dropAll", arguments=("D",))
    copy = flow.program("copyWord", arguments=tuple("CXYZ"))
    bump = flow.program("bumpFlow", arguments=tuple("CYKZT"))
    clear_c = flow.program("dropAll", arguments=("C",))

    def move(src, dest):
        body = flow.program("transferRun", arguments=(src, dest, "T"))
        return flow.program("times", arguments=("B", "Z", body))

    back = (".seq", clear_c, (".seq", move("X", "Y"), move("Y", "C")))
    peek = flow.program("peekRun", arguments=tuple("PKY"))
    cases = 0
    for M in (1, 2, 4, 6):
        for r in range(4):
            s = {"B": [True]*M}
            if r:
                s["A"] = [True]*r
            clock, result = run((".seq", start, (".seq", scan, clear)), s)
            assert result == s and clock == offsets(M, r)[1]
            cases += 1
        for m in [(1,)*M, tuple(1+i%3 for i in range(M))]:
            for k in range(M):
                s = {"B": [True]*M, "C": unary_list(m), "P": [True]*k+[False]}
                clock, result = run((".seq", peek, (".seq", copy, (".seq", bump, back))), s)
                assert result == s and clock+1 == slot_ticks(m, k)
                cases += 1
    return cases


ISOLATED = (1, 1, 1)+(0,)*8


def predictions():
    """Compare the unit component at each original width, before any levels."""
    hist = literal(6, ISOLATED)
    assert hist == profile(6, ISOLATED)
    assert hist.total() == 2538 and [hist[r, 1] for r in range(3)] == [55, 43, 1]
    args, body = reader["body"]("EdgeUnit", "edgeUnitPrice")
    assert args == "(W : ℕ)"
    polynomial = {"price": (["W"], [body])}
    for n in range(3, 7):
        _, _, W = dimensions(2, n)
        ticks = unit_root(2, W, ISOLATED)
        value = reader["evaluate"](polynomial, "price", reader["polynomial"](W))
        assert value == reader["polynomial"](ticks)
        yield f"EdgeUnit n {n} width {W} ticks {ticks}."


def check():
    print(f"Matched {check_controls()} Boolean offset sweeps and slot histories.")
    print(f"Matched the 2,538-visit unit tree and {len(list(predictions()))} original widths.")
    for pop in [(1, 1)+(0,)*9, ISOLATED]:
        hist = profile(6, pop)
        values = []
        for W in (32, 36, 40):
            t = unit_root(2, W, pop)
            values.append(t)
            assert charges(6, W, hist)[0] + closing(6, W, hist) < t
        assert values[0]+values[2]-2*values[1] == (
            closing(6, 32, hist)+closing(6, 40, hist)-2*closing(6, 36, hist))
        print(f"Unit census {pop} at 32, 36, 40 bits: {values}.")
    G, _, W = dimensions(2, 3)
    m = unit_root(2, W, ISOLATED)
    hist = profile(6, ISOLATED)
    assert closing(6, W, hist) < m <= closing(6, W, hist)+residual_cap(3, W)
    assert m == (values[0] + (values[1]-values[0])*((W-32)//4)
                 + (values[2]+values[0]-2*values[1])*comb((W-32)//4, 2))
    assert m == 5688*W**2 + 206049*W + 839536
    print(f"Predicted unit root at original width: {m}.")
    print(f"Four short roots: {4*values[2]}.")
    answer, last, cuts = compare(3, {(0, 1)})
    assert answer == 3 and len(cuts) == 1
    _, clean, prep, sweep, setup, _ = components(2, 3)
    known = last+cuts[0][0] + clean+prep+sweep+setup + (G-1)*m + positive(G-1, W, 11)
    lo, hi, _ = grid_interval(2, 3)
    # Independent of the repeated-target table and sign calculations.
    sample = json.loads(Path(__file__).with_name("clock-predictions.json").read_text())["one_edge"][0]
    predicted = known + int(sample["grid"])
    assert sample["n"] == 3 and lo <= int(sample["grid"]) <= hi
    assert str(predicted) == sample["paired"] and str(predicted+11) == sample["adaptive"]
    print(f"Paired duration excluding the grid: {known}.")
    for delta in [0, 11]:
        prefix = commonprefix([str(known+lo+delta), str(known+hi+delta)])
        print(f"Offset {delta}, {len(prefix)} common leading digits of {len(str(known+hi+delta))}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
