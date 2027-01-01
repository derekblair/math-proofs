"""Check the record arithmetic, excluding the point solvers.

On small masks interpret the reader, unary transfer, conversion and writes
with a supplied numerator at each call. For actual dimensions calculate
the fixed part and the grid budget without materializing the stacks.
"""
from itertools import product
from os.path import commonprefix

import check_flow as flow
import check_interpolation as interp
from check_lagrange import cost, defs, reader
from check_root import root_charge
from check_width import prepare_ticks, primitive


def check_source():
    for module, name, expected in [
        ("SampleRound", "fromMask", ".seq (Reader.reader mask grid save source idx aux) (evaluate p)"),
        ("SampleRound", "evaluate", ".seq (transferAll source samples tmp) "
         "(.seq (sweep p) (oneWord pw tmp den))"),
        ("SampleSweep", "sweep", ".loop (peekCode samples) (emit p)"),
        ("SampleSweep", "alu", "⟨a,b,c,d,e,f,g⟩"),
        ("SampleSweep", "emit", ".seq (moveRun samples point) <| "
         ".seq (natWordFlow alu pw base point save one z tmp aux) <| "
         ".seq p <| .seq (moveWord total tab tmp) (moveWord z tab tmp)"),
    ]:
        assert " ".join(reader["body"](module, name)[1].split()) == expected, name


def check_growth():
    """Coefficientwise comparisons after using the extremal point sums."""
    n, u, c = map(reader["var"], "nuc")
    x = n+1
    W = 8*u*x**3
    lead = 36*u*x**5
    error = reader["evaluate"](defs, "sweepError", u, c)
    for a, twice_sum, bound, upper in [
        (x, x**2, lead, False), (x+c, (x+c)**2, lead+error*x**4, True)
    ]:
        twice = reader["evaluate"](defs, "sweepCharge", 2*a, W, 2*a, twice_sum) + 3*W+7
        # Poly.__sub__ rejects a negative coefficient.
        difference = 2*bound - twice if upper else twice - 2*bound
        assert difference and all(value > 0 for value in difference.values())
    h = reader["var"]("h")
    root = reader["evaluate"](defs, "rootCharge", h, n, W)
    margin = reader["evaluate"](defs, "setupError", u, c, h)
    assert root*x - 2*lead
    assert 2*lead + margin*x**4 - (root*(x+c) + (x+c)**2)


def unary_list(points):
    return [bit for t in points for bit in [True]*t+[False]]


def simulate():
    alu = dict(zip(("lhs", "rhs", "out", "factor", "saved", "result", "quo"), "abcdefg", strict=True))
    convert = flow.program("natWordFlow", arguments=(alu, "pw", "base", "point", "save", "one", "z", "tmp", "aux"))
    cases = 0
    for G in range(7):
        for mask in product((False, True), repeat=G):
            nodes = [i+1 for i, bit in enumerate(mask) if bit]
            for W in (1, 2, 4, 9):
                def word(t):
                    return [bool((t >> i) & 1) for i in range(W)]

                m = flow.Machine([], 10000)
                m.stacks.update(mask=list(mask), grid=[True]*G, pw=[True]*W)
                m.run(primitive("reader", "mask", "grid", "save", "source", "idx", "aux"))
                assert m.stacks["source"][::-1] == unary_list(nodes)
                assert m.clock == 3*G+1 + 2*sum(nodes)+4*len(nodes)
                m.run(primitive("transferAll", "source", "samples", "tmp"))
                pending, table = nodes[::-1], []
                while m.issue(primitive("peekCode", "samples")):
                    t = pending.pop(0)
                    m.run(primitive("moveRun", "samples", "point"))
                    m.run(convert)
                    assert m.stacks["point"] == [True]*t and m.stacks["z"][::-1] == word(t)
                    assert m.stacks["samples"][::-1] == unary_list(pending)
                    assert m.stacks["tab"][::-1] == table
                    # Supply the kernel postcondition without charging a solve.
                    m.stacks["point"].clear()
                    m.stacks["total"] = word(-t)[::-1]
                    m.run(primitive("moveWord", "total", "tab", "tmp"))
                    m.run(primitive("moveWord", "z", "tab", "tmp"))
                    table = word(t)+word(-t)+table
                assert not pending
                m.run(primitive("oneWord", "pw", "tmp", "den"))
                target = dict(pw=[True]*W, idx=[True]*len(nodes), tab=table, den=word(1))
                assert m.contents() == {k: v for k, v in target.items() if v}
                assert m.clock == cost("sweepCharge", G, W, len(nodes), sum(nodes))
                cases += 1
    return cases


def components(h, n):
    G, _, W = interp.dimensions(h, n)
    missing = interp.rejected(h)
    assert all(1 <= t <= G for t in missing)
    a = G-len(missing)
    S = G*(G+1)//2-sum(missing)
    assert n+1 <= a <= G and a*(a+1) <= 2*S <= G*(G+1)
    setup = 0
    if h:
        setup = a*root_charge(h, n, W, 0)+S
        assert setup == a*cost("rootCharge", h, n, W)+S
    return (S, cost("cleanCost", h, n), prepare_ticks(h, n),
            cost("sweepCharge", G, W, a, S), setup, cost("gridOfCost", h, n))


def predictions():
    for h, sizes in [(0, range(6)), (2, range(2, 6))]:
        for n in sizes:
            S, clean, prep, sweep, setup, grid = components(h, n)
            yield (f"Production h {h} n {n} sum {S} cleanup {clean} width {prep} "
                   f"sweep {sweep} setup {setup} gridBound {grid}.")


if __name__ == "__main__":
    check_source()
    check_growth()
    print(f"Checked {simulate()} mask sweeps with supplied numerators and four polynomial inequalities.")
    assert len(list(predictions())) == 10
    S, clean, prep, sweep, setup, grid = components(2, 3)
    assert clean+prep+sweep > 2**1215 and clean+prep+sweep+setup > 2**1216
    print(f"Ten production formulas. At h=2, n=3 the sum is {S}.")
    for name, charge in [("points", clean+prep+sweep), ("recursive calls", clean+prep+sweep+setup)]:
        prefix = commonprefix([str(charge), str(charge+grid)])
        print(f"Excluding {name}, adding up to {grid} grid transitions preserves "
              f"{len(prefix)} of {len(str(charge))} digits beginning {prefix[:20]}.")
