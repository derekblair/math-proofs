"""Weighted paired replay on antichains, from the input bits through halt.

Use the parsed controller, grid, scale, mask reader, unary indices, output
narrowing and final loop. Keep full-width arithmetic words as integers,
with transition charges for the omitted scans. No shortened grid, supplied
record, result word or halt time. The omitted scans preclude a literal TM2 measurement.
"""
from functools import lru_cache
from math import factorial

import check_drain as drain
import check_flow as flow
import check_grid as grid
import check_interpolation as interp
import check_lagrange as lag
import check_production as production
from check_empty_clock import check_price, prices
from check_grid_minors import GridMinorMachine
from check_grid_setup import setup_programs
from check_lagrange import cost, reader
from check_segments import controllers, entry_store, word
from check_width import primitive, run_lengths


@lru_cache(None)
def programs():
    grid.check_source()
    production.check_source()
    check_price()
    lag.check_source()
    for module, name, expected in [
        ("Scale", "prepare", ".seq buildScale finishWidth"),
        ("Lagrange", "Lag.setIndex", ".seq (copyAll (l i') (l .idx) (l .t1)) (drop (l .idx))"),
        ("Lagrange", "Lag.innerStep", ".seq (l.setIndex .kc) (.seq (cmpFlow (l .c2) (l .kc) "
         "(l .cx) (l .cxd) (l .ne) (fun o => o != .eq)) (.test (popCode (l .ne)) "
         "(.seq (l.readPoint .pj) l.mulWeight) (dropAll (l .idx))))"),
        ("Lagrange", "Lag.outer", "times (l .cnt) (l .c2) (l.outerStep)"),
        ("Lagrange", "Lag.outerStep", ".seq (l.readRecord) (.seq (l.oneWeight) "
         "(.seq (l.inner) (l.addTerm)))"),
        ("Lagrange", "Lag.inner", "times (l .kn) (l .kc) (l.innerStep)"),
        ("Lagrange", "Lag.finish", ".seq (Arith.binInto l.u (l .an) (l .ad) (l .q) (l .t1) "
         "(Arith.divFlow l.u)) (.seq (Grid.popWord wd (l .t2) (l .q) (l .vo) (l .t1)) "
         "(.seq (moveWord (l .vo) out (l .t1)) (.seq (dropAll (l .q)) (l.cleanup))))"),
        ("Lagrange", "Lag.cleanup", ".seq (dropAll (l .cnt)) (.seq (dropAll (l .tab)) "
         "(.seq (dropAll (l .den)) (.seq (dropAll (l .pw)) (.seq (dropAll (l .qw)) "
         "(.seq (dropAll (l .wid)) (dropAll (l .kn)))))))"),
    ]:
        assert " ".join(reader["body"](module, name)[1].split()) == expected, name
    assert "(copyAll (l .cnt) (l .kn) (l .t1))" in reader["body"]("Lagrange", "Lag.setup")[1]
    local = {name: (args.split(), reader["body"]("GridFilter", name)[1], name == "bitCode")
             for name, args in [("bitCode", "A B"), ("popWord", "I I' A B T")]}
    narrow = flow.program("popWord", local_defs=local,
                          arguments=(".work.wd", "t2", "q", "vo", "t1"))
    scale = flow.program("buildScale", extra={**interp.BUILDERS, "UnaryPower": "powerU advancePower"})
    finish = flow.program("finishWidth", extra=interp.BUILDERS, primitives=interp.UNARY)
    return (setup_programs(), grid.filter_program(), flow.program("clean", extra={"SweepMount": "clean"}),
            scale, finish, narrow, drain.last_loop())


def rename(m, ports):
    """Move the same stacks between the register names of successive subflows."""
    for old, new in ports.items():
        assert not m.stacks[new]
        m.stacks[new] = m.stacks.pop(old, [])


def divide(W, num, den):
    assert max(abs(num), abs(den)).bit_length() < W and den
    value, remainder = divmod(num, den)
    assert remainder == 0 and value >= 0
    return value, (11 + 2*(num < 0) + 2*(den < 0))*(W+1) + cost("Div.ticks", W, W)


def sample(W, n, t):
    """The two cells use the old vector and a shared dot product at every level."""
    x = y = num = den = 1
    for level in range(1, n+1):
        num = t*x + (2*t+1)*y
        x, y = num + t*x*level, num + (2*t+1)*y*level
        den *= level
        assert max(x, y, den).bit_length() < W
    v, division = divide(W, num, den)
    assert v == interp.at(interp.records(0, (n,)), t)
    return v, 1 + cost("Two.assembleCost", W-1, n, t) + division + 2*W+2


def sweep(m, n, G, W):
    """Read the mask, take pending points in reverse, prepend each record."""
    start = m.clock
    m.run(primitive("reader", "mask", "grid", "save", "source", "idx", "aux"))
    m.run(primitive("transferAll", "source", "samples", "tmp"))
    records = []
    extra = 3*(W-1)+7  # final common denominator one
    solves = 0
    while m.issue(primitive("peekCode", "samples")):
        m.run(primitive("moveRun", "samples", "point"))
        point = m.stacks.pop("point")
        t = len(point)
        assert all(point) and 1 <= t <= G
        v, ticks = sample(W, n, t)
        solves += ticks
        records.insert(0, (t, v))
        extra += cost("overhead", W-1, t) - (t+1)  # moveRun already executed
    assert [t for t, _ in records] == list(range(1, G+1))
    assert m.stacks["idx"] == [True]*G
    assert extra + m.clock-start == cost("sweepCharge", G, W, G, G*(G+1)//2)
    return records, extra + solves


def indices(m, counter, saved):
    """Both times loops restore their counters. setIndex copies then drops one."""
    k = len(m.stacks[counter])
    expected = 0
    while m.issue(primitive("timesCode", counter, saved)):
        assert not m.stacks["index"]
        m.run(primitive("copyAll", saved, "index", "t1"))
        m.run(primitive("drop", "index"))
        assert m.stacks["index"] == [True]*expected
        yield len(m.stacks["index"])
        expected += 1
    m.run(primitive("moveAll", saved, counter))
    assert k == expected and m.stacks[counter] == [True]*k


def reconstruct(m, records, W, narrow, loop):
    """Count every diagonal test on stacks, charging wide record reads and products."""
    start = m.clock
    k, w = len(records), len(m.stacks[".work.wd"])
    m.run(primitive("copyAll", "idx", "lag.kn", "t1"))
    extra = cost("lagSetupCost", k, W) - (2*k+2)
    num, den = 0, 1
    for i in indices(m, "idx", "c2"):
        t, v = records[i]
        m.stacks["index"].clear()
        extra += cost("Records.readCost", i, 2*W) + 2*(4*W+3) + cost("oneWeightCost", W)
        a, b = 1, 1
        for j in indices(m, "lag.kn", "kc"):
            m.run(primitive("cmpFlow", "c2", "kc", "cx", "cxd", "ne", ("!=", ".eq")))
            if m.issue(primitive("popCode", "ne")):
                u = records[j][0]
                assert j != i
                m.stacks["index"].clear()
                a, b = a*u, b*(u-t)
                extra += cost("readPointCost", j, W) + cost("mulWeightCost", W)
            else:
                assert j == i
                m.run(primitive("dropAll", "index"))
        num, den = num*b + v*a*den, den*b
        extra += cost("addTermCost", W)
    assert (num, den) == interp.lagrange_pair(records, W)
    value, division = divide(W, num, den)
    # Keep one high zero after the low word to check where popWord stops.
    assert w < W
    m.stacks["q"] = [False] + word(w, value)[::-1]
    m.run(narrow)
    m.run(primitive("moveWord", "vo", ".work.out", "t1"))
    assert m.stacks.pop("q") == [False]
    extra += 6*W+6 + division + (W-w+1)
    m.run(primitive("dropAll", "idx"))
    extra += cost("lagCleanupCost", k, W) - 2*(k+1)
    assert m.stacks["lag.kn"] == [True]*k
    m.run(loop)
    assert extra + m.clock-start == lag.nested(k, W, w, num < 0, den < 0)
    return extra


class EntryMachine(GridMinorMachine):
    """The Boolean stack clock and the charges for compressed words stay separate."""

    def run(self, tree):
        if tree[:2] != ("observe", "pairedInterpolation"):
            return super().run(tree)
        assert not self.observed["pairedInterpolation"]
        self.observed["pairedInterpolation"].append(self.clock)
        self.first = self.clock
        n = len(self.stacks[".size"])
        expected = entry_store(flow.encode(n, set()), [], [], (n,), 0)
        entry = self.contents()
        assert entry == {k: v for k, v in expected.items() if v}
        (sizes, tables), filter_grid, clean, scale, *_ = programs()
        self.run(sizes)
        self.run(tables)
        rename(self, {"slot.grid": "G", "grid.Wd": "wid", "grid.Qc": "Mz"})
        self.run(filter_grid)
        self.grid = self.clock-self.first
        self.marks = len(self.stacks["G"])
        assert self.marks == n+49 and self.stacks["Mask"] == [True]*self.marks
        assert self.grid == grid.grid_interval(0, n)[0]
        rename(self, {"G": "grid", "Mask": "mask", "wid": "z", "Mz": "a"})
        self.run(clean)
        before = self.clock
        assert before-self.first-self.grid == cost("cleanCost", 0, n)
        self.run(scale)
        self.scale = self.clock-before
        assert (self.first, self.grid, self.clock-self.first) == entry_charges(n)
        base = self.stacks["base"]
        assert all(base) and len(base) == 66283 and self.scale == 333893
        self.after_scale(n, entry)

    def after_scale(self, n, entry):
        finish, narrow, loop = programs()[-3:]
        base = self.stacks.pop("base")
        width_cost, final = run_lengths(finish, {"size": n, "base": len(base)})
        W = final["pw"]
        assert W == interp.dimensions(0, n)[2]
        assert final == ({"pw": W, "size": n} if n else {"pw": W})
        assert width_cost == cost("Builder.finishCost", len(base), n)
        records, sweep_cost = sweep(self, n, self.marks, W)
        self.values = [v for _, v in records]
        lag_cost = reconstruct(self, records, W, narrow, loop)
        self.extra = width_cost + sweep_cost + lag_cost
        self.returned = self.contents()
        assert self.returned == {**entry, ".work.out": word(n*n+2, 1)}
        self.back = self.clock


def entry_charges(n):
    """Read the three scalar charges from Lean for comparison with observed boundaries."""
    _, twice = reader["body"]("EntryDistance", "entryDistance")
    assert twice.endswith(" / 2")
    defs = {"twice": (["n"], [twice.removesuffix(" / 2")])}
    for name in ("entryGridTicks", "entryFrontTicks"):
        _, expr = reader["body"]("EntryScale", name)
        defs[name] = (["n"], [expr])

    def charge(name):
        value = reader["evaluate"](defs, name, reader["polynomial"](n))
        assert value.keys() <= {""}
        return value.get("", 0)

    return charge("twice")//2, charge("entryGridTicks"), charge("entryFrontTicks")


def predictions():
    if not __debug__:
        raise RuntimeError("enable assertions for interpolation checks")
    body = controllers()[0]
    for n in range(6):
        m = EntryMachine(flow.encode(n, set()), 4_000_000)
        assert m.framed(body)
        answer = factorial(n)
        assert m.contents() == {".output": flow.digits(answer)}
        ticks = m.clock + m.extra
        assert ticks == prices(n)[0]
        last = m.clock-m.back
        loop = programs()[-1]
        drain.private(loop, m.returned, m.marks)
        drain.resume(loop, body, m.returned, m.marks, last, answer)
        values = ",".join(map(str, m.values))
        yield (f"Entry n {n} first {m.first} grid {m.grid} scale {m.scale} marks {m.marks} "
               f"last {last} count {answer} local {ticks-m.first} records {values} paired {ticks}.")


if __name__ == "__main__":
    print(*predictions(), sep="\n")
    print("Six weighted paired replays. Transition formulas cover the omitted wide-word scans.")
