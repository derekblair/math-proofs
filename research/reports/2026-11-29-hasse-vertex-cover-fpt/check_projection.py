"""Check the three weighted blocks of a paired antichain run.

The parsed caller runs from the header to the unique interpolation
and from its return through halt. Inside the call, grid charges, unary
lengths and signed integer arithmetic replace long instruction scans.
"""
from math import factorial

import check_flow as flow
import check_interpolation as interp
from check_empty_clock import prices
from check_entry import entry_charges, sweep
from check_grid import filter_ticks
from check_grid_setup import setup_ticks
from check_lagrange import nested
from check_segments import controllers, entry_store, word
from check_width import run_lengths


class Caller(flow.Machine):
    """Observe the source of each caller instruction, including the halt."""

    def __init__(self, bits):
        super().__init__(bits, None, stop_at_grid=True)
        self.areas = [0, 0, 0, 0]

    def account(self, count):
        for i, key in enumerate((".source", ".work.acc", ".value", ".output")):
            self.areas[i] += count * len(self.stacks[key])

    def tick(self):
        super().tick()
        self.account(1)


def predictions():
    if not __debug__:
        raise RuntimeError("enable assertions for projection checks")
    interp.check_wiring()
    body = controllers()[0]
    tail, = flow.continuations(body, "pairedInterpolation")
    clean = flow.program("clean", extra={"SweepMount": "clean"})
    prepare = interp.builders()[1]
    for n in range(6):
        bits = flow.encode(n, set())
        m = Caller(bits)
        assert not m.framed(body)
        first = m.clock
        assert m.observed["pairedInterpolation"] == [first]
        entry = m.contents()
        approach = m.areas.copy()
        expected = entry_store(bits, [], [], (n,), 0)
        assert entry == {k: v for k, v in expected.items() if v}

        # The active column is absent from both two-row grid tables.
        G, gw, W = interp.dimensions(0, n)
        ticks, mask = filter_ticks(gw-1, G, [[], []], [[], []])
        grid = setup_ticks(0, n) + ticks
        assert (first, grid) == entry_charges(n)[:2] and mask == [True]*G
        m.stacks.update(grid=[True]*G, mask=mask[::-1], z=[True]*gw, a=[True]*2)
        m.run(clean)
        assert m.contents() == dict(entry, grid=[True]*G, mask=mask)

        # Keep the long width and table separate from the Boolean stacks.
        bank = dict(size=n, grid=G, mask=G, counts=len(entry["slot.counts"]))
        width_ticks, final = run_lengths(prepare, bank)
        assert final == {k: v for k, v in dict(bank, pw=W).items() if v}
        records, extra = sweep(m, n, G, W)
        production = m.clock-first + width_ticks + extra
        assert m.contents() == dict(entry, idx=[True]*len(records))
        assert all(v == sum(t**i * (2*t+1)**(n-i) for i in range(n+1)) for t, v in records)

        # Select the two division signs from the unreduced accumulator.
        k = len(m.stacks.pop("idx"))
        w = len(m.stacks[".work.wd"])
        num, den = interp.lagrange_pair(records, W)
        reconstruction = nested(k, W, w, num < 0, den < 0)
        result = word(w, num//den)
        m.stacks[".work.out"] = result[::-1]
        assert m.contents() == {**entry, ".work.out": result}

        # Internal interpreter calls above use local names. Charge the
        # three complete intervals exactly once on the parked caller.
        m.areas = approach
        m.account(grid + production + reconstruction)
        back = m.clock
        assert m.framed(tail, start=".body")
        last = m.clock-back
        answer = factorial(n)
        assert m.contents() == {".output": flow.digits(answer)}
        steps = first + grid + production + reconstruction + last
        assert steps == prices(n)[0]
        # The value port first gains w bits, then loses all w. The
        # output port gains only the canonical digits just before halt.
        digits = answer.bit_length()
        assert m.areas[2:] == [w*(w+1), digits*(digits+1)//2]
        assert num == den and den != 0
        yield (f"Projection n {n} first {first} grid {grid} production {production} "
               f"reconstruction {reconstruction} last {last} blocks {first+last+3} "
               f"steps {steps} count {answer} areas {','.join(map(str, m.areas))}.")


if __name__ == "__main__":
    print(*predictions(), sep="\n")
