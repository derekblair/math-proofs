"""Count the transitions of SampleSweep.prepare without storing unary words.

Use the parsed Lean register wiring. Collapse constant-body loops by
multiplication and variable-body loops by geometric sums. Validate those
summaries against small step-by-step executions of the unary code.
The grid, point solver, and Lagrange reconstruction are separate flows.
"""
from collections import Counter
from functools import lru_cache

import check_flow as flow
import check_interpolation as interp


def power_ticks(exponent, base=None):
    """Start with one cell. Each pass tests the counter, doubles or
    multiplies the current power, then eventually restores one cell.
    The two final empty-stack tests are included even at exponent zero.
    """
    if base is None:
        # Doubling p uses two copies and one drain, costing 5p+5.
        return 3 + 7*exponent + 5*(2**exponent - 1)
    # Multiplication followed by draining p, copying p*b and draining
    # the product costs 5(b+1)p+6. Geometric summation includes b=1.
    powers = exponent if base == 1 else (base**exponent - 1)//(base-1)
    return 3 + 8*exponent + 5*(base+1)*powers


def run_lengths(tree, initial):
    """Run the width recipe on integer stack lengths, including scratch."""
    s = Counter(initial)

    def run(node):
        op, *args = node
        if op == ".seq":
            return run(args[0]) + run(args[1])
        assert op in interp.UNARY and len(set(args)) == len(args)
        if op == "put":
            dest, bit = args
            assert bit is True
            s[dest] += 1
            return 1
        if op == "dropAll":
            return s.pop(args[0], 0) + 1
        if op == "copyAll":
            src, dest, tmp = args
            assert not s[tmp]
            s[dest] += s[src]
            return 2*s[src] + 2
        if op == "mulU":
            x, save, y, dest, tmp = args
            assert not s[save] and not s[tmp]
            s[dest] += s[x]*s[y]
            return s[x]*(2*s[y] + 4) + 2
        exp, save, dest, *tail = args
        base = s[tail.pop(0)] if op == "powerU" else None
        assert not any(s[k] for k in [save, dest, *tail])
        s[dest] = (2 if base is None else base)**s[exp]
        return power_ticks(s[exp], base)

    ticks = run(tree)
    return ticks, +s


def prepare_ticks(h, n):
    """Predict the original width construction on a grid of dimensions h,n."""
    grid, _, width = interp.dimensions(h, n)
    bank = Counter(core=h, size=n, grid=grid, mask=grid, counts=n+h+(h+1)**2)
    ticks, final = run_lengths(interp.builders()[1], bank)
    assert final == Counter(bank, pw=width)
    return ticks


@lru_cache(None)
def primitive(name, *args):
    return flow.program(name, arguments=args)


class UnaryMachine(flow.Machine):
    """Expand the right-associated sequence written with Lean's <| syntax."""

    def run(self, tree):
        if tree[0] != "advancePower":
            return super().run(tree)
        _, p, b, d, u, t = tree
        self.run(primitive("mulU", p, u, b, d, t))
        self.run(primitive("dropAll", p))
        self.run(primitive("copyAll", d, p, t))
        self.run(primitive("dropAll", d))


def check_literal():
    extra = {**interp.BUILDERS, "UnaryPower": "powerU advancePower"}
    _, body, _ = flow.definitions(extra)["advancePower"]
    assert " ".join(body.split()) == (
        ".seq (mulU P U B D T) <| .seq (dropAll P) <| .seq (copyAll D P T) (dropAll D)")

    @lru_cache(None)
    def programs(name, arguments):
        return (flow.program(name, extra=extra, primitives={"advancePower"}, arguments=arguments),
                flow.program(name, extra=extra, primitives=interp.UNARY, arguments=arguments))

    def compare(name, arguments, inputs):
        detailed, summary = programs(name, arguments)
        machine = UnaryMachine([], 1_000_000)
        for key, length in inputs.items():
            machine.stacks[key] = [True]*length
        machine.run(detailed)
        ticks, final = run_lengths(summary, inputs)
        assert ticks == machine.clock
        assert machine.contents() == {key: [True]*length for key, length in final.items()}

    # At h=0 the entire scale passes through ordinary Boolean stacks.
    # Even here its subsequent cube is too large for a literal check.
    compare("buildScale", (), {"size": 3, "mask": 2, "grid": 2, "counts": 4})
    for exponent in range(7):
        compare("pow2U", "espdt", {"e": exponent})
        for base in range(5):
            compare("powerU", "espbdut", {"e": exponent, "b": base})
    for scale in range(5):
        for n in range(5):
            compare("finishWidth", (), {"base": scale, "size": n})


def source_scale(h, cost):
    """Sum the per-pass charges read from Lean before the final cube."""
    def doubles(e):
        ticks = 1 + sum(cost("dblCost", 2**j)+1 for j in range(e)) + e + 2
        assert ticks == power_ticks(e)
        return ticks

    r, m = cost("rows", h), cost("cols", h)
    b = m + 1
    power = 1 + sum(cost("advanceCost", b**j, b)+1 for j in range(r)) + r + 2
    assert power == power_ticks(r, b)
    return (cost("dimensionsCost", h)
            + cost("sampleFactorCharge", h, doubles(16*(2*h+1)**2))
            + cost("degreeCharge", h, doubles(r), doubles(m))
            + cost("entryCharge", h, power)
            + cost("scaleFlowCost", h))


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    from check_lagrange import cost, reader

    check_literal()
    print("Matched 68 Python step-by-step unary runs including the full h=0 scale.")
    for module, name, expected in [
        ("GridSize", "pow2Ticks", "1 + ((∑ j ∈ Finset.range e, (dblCost (2^j) + 1)) + e + 2)"),
        ("UnaryPower", "powerTicks", "1 + ((∑ j ∈ Finset.range e, (advanceCost (b^j) b + 1)) + e + 2)"),
        ("Scale", "sampleFactorFlowTicks", "sampleFactorCharge h (pow2Ticks (2*(2*(2*(2*((2*h+1)^2))))))"),
        ("Scale", "degreeFlowTicks", "degreeCharge h (pow2Ticks (rows h)) (pow2Ticks (cols h))"),
        ("Scale", "entryFlowTicks", "entryCharge h (powerTicks (cols h+1) (rows h))"),
        ("Scale", "scaleTicks", "dimensionsCost h + (sampleFactorFlowTicks h + "
                                 "(degreeFlowTicks h + (entryFlowTicks h + scaleFlowCost h)))"),
        ("Scale", "prepareTicks", "scaleTicks h + finishCost (Reader.scale h) n"),
    ]:
        assert " ".join(reader["body"](module, name)[1].split()) == expected, name
    _, build_scale, _ = interp.builders()[1]
    for h in range(9):
        scale_time, store = run_lengths(build_scale, {"core": h})
        m = store["base"]
        assert store == Counter(core=h, base=m)
        # The polynomial reader limits exponents to 32. The rows and
        # columns defining the entry factor stay below that cap for h≤2.
        if h <= 2:
            assert source_scale(h, cost) == scale_time
        for n in (*range(16), 10**6):
            x = m*(n+1)
            finish = 37*x**3 + 7*x*x + 10*x + 5*m + 3*n + 32
            assert finish == cost("Builder.finishCost", m, n)
            assert prepare_ticks(h, n) == scale_time + finish
    print("Matched the scale charges for h≤2, 153 cubic finishing times and final stores.")
    for h, n in [(0, 0), (2, 3)]:
        ticks = prepare_ticks(h, n)
        print(f"Width preparation h {h} n {n} takes {ticks} predicted transitions.")


if __name__ == "__main__":
    check()
