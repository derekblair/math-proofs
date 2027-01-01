"""Observe the original width code one instruction at a time.

Start with the same header, grid and scale interpreter as check_entry.
Use the parsed finishWidth with *no* collapsed unary operators. Stop at
the third square test. The independent adaptive run goes through halt.
"""
from functools import lru_cache
from math import factorial

import check_flow as flow
from check_entry import EntryMachine, controllers, entry_charges, interp, prices, rename


@lru_cache(None)
def width_program():
    return flow.program("finishWidth", extra=interp.BUILDERS)


def boundaries(n, m):
    """Positions relative to the end of the scale builder."""
    x = m*(n+1)
    setup = (2*n+2) + 1 + (m*(2*(n+1)+4)+2) + (2*x+2)
    row = 2*x+3
    return setup, row


class SquareProbe(EntryMachine):
    watching = False

    def issue(self, tree):
        if not self.watching:
            return super().issue(tree)
        # Observe the transition from one cell to empty, before the
        # empty test and the restoration from tmp. Retain no history.
        had_c = bool(self.stacks["c"])
        out = super().issue(tree)
        if had_c and not self.stacks["c"]:
            self.falls.append((self.clock-self.first, len(self.stacks["d"])))
        return out

    def after_scale(self, n, entry):
        self.front = self.clock-self.first
        self.m = len(self.stacks["base"])
        self.x = self.m*(n+1)
        setup, row = boundaries(n, self.m)
        self.fuel = self.clock + setup + 2*row
        self.falls = []
        rename(self, {".size": "size"})
        self.original = self.contents()
        self.watching = True
        self.run(width_program())
        raise AssertionError("width builder returned before the third square test")


def probe(n):
    paired, adaptive = controllers()
    bits = flow.encode(n, set())
    m = SquareProbe(bits, 4_000_000)
    assert not m.framed(paired) and m.watching and m.clock == m.fuel
    x = m.x
    setup, row = boundaries(n, m.m)
    first = entry_charges(n)[2] + setup + x + 1
    assert m.falls == [(first, x), (first+row, 2*x)]
    target = dict(m.original, a=[True]*(n+1), b=[True]*(x-2), c=[True]*x,
                  d=[True]*(2*x), save=[True]*2)
    assert m.contents() == target
    # No predicted budget drives this independent run.
    a = flow.Machine(bits, None)
    assert a.framed(adaptive)
    assert not a.observed["pairedInterpolation"] and a.clock == prices(n)[1]
    assert a.contents() == {".output": flow.digits(factorial(n))}
    return (f"Steps n {n} setup {m.front+setup} empty {m.falls[0][0]},{m.falls[1][0]} "
            f"live {m.clock-m.first} product {len(m.stacks['d'])} adaptive {a.clock} "
            f"count {factorial(n)}.")


def predictions():
    if not __debug__:
        raise RuntimeError("enable assertions for step checks")
    for n in range(6):
        yield probe(n)


if __name__ == "__main__":
    print(*predictions(), sep="\n")
