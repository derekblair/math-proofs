"""Count Layout.sizes and Layout.tables before the original grid filter.

Run the unary builder by length. Sum the entries at their actual column,
slot and width. Small tests run both tables on Boolean stacks and compare
their contents and clocks, including at widths where powers wrap around.
"""
from collections import Counter

import check_flow as flow
import check_interpolation as interp
from check_lagrange import cost, reader
from check_width import power_ticks, run_lengths


def dimensions(h, n):
    """Arguments of Grid.filterCost. Each grid word has W+1 bits."""
    M, c = 2*h+2, h*(h+3)
    G = n+1 + (c+1)*2**(c+1+M)*(M+1)*M
    W = (c+1)*(M*(c+1) + G + c+1)
    return M, c, W, G


def accept_ticks(W, h, q, p):
    """Both cmpFlow restores cost min(x,y)+1. Each failed condition
    pushes a bit, which the emitter later drains. A successful entry
    takes two extra steps to replace the low zero with a one.
    """
    def cmp_ticks(x, y):
        return 3*min(x, y)+3

    ticks = cmp_ticks(h, p) + 1
    if p < h:
        d = 2*(p+1)
        failures = int(q != d)
        ticks += 2*(2*p+2) + 2 + cmp_ticks(q, d) + 1+failures + d+1
    else:
        a, b = divmod(p-h, h+1)
        g, y = divmod(q, 2)
        # The final comparison of each division sees only the remainder.
        ticks += cost("Layout.decodeCost", p, h) - 3*(h+1-b)
        ticks += cost("Layout.slotCost", q) - 3*(2-y)
        failures = (y == 0) + (g < a) + (h < g+b)
        ticks += 3 + failures + cmp_ticks(a, g) + (2*g+2) + cmp_ticks(g+b, h)
        ticks += (g+b+1) + (a+1) + (y+1) + (g+1)
    return ticks + cost("Layout.emitCost", W, failures) - 2*(failures > 0)


def tables_ticks(h, W):
    M, c = 2*h+2, h*(h+3)
    # Two nested counted loops per table. The power program has no
    # data-dependent branches once p, q and the word width are fixed.
    overhead = cost("countsCost", h) + 2*cost("buildCost", M, c, 0)
    return overhead + sum(accept_ticks(W, h, q, p) + cost("powCost", W, q, p)
                          for p in range(c) for q in range(M))


def size_ticks(h, n):
    """Compare the parsed stack program with the arithmetic in sizes_exact."""
    M, c, W, G = dimensions(h, n)
    initial = {"slot.core": h, ".size": n}
    ticks, final = run_lengths(interp.builders()[0], initial)
    assert final == Counter(initial, **{"slot.grid": G, "grid.Wd": W+1})
    grid = cost("pointSizeCharge", c+1, M, n, power_ticks(M+c+1))
    assert ticks == cost("sizeCharge", h, n, grid) <= cost("sizesCost", h, n)
    return ticks


def setup_ticks(h, n):
    return size_ticks(h, n) + tables_ticks(h, dimensions(h, n)[2])


def registers(key):
    # GridLayout calls the output port of its arithmetic unit aout.
    return flow.layout(".aout" if key == ".out" else key)


class TableMachine(flow.Machine):
    def arithmetic(self, wiring, multiply):
        name, r = wiring
        assert (name, r) == ("alu", registers)
        fields = ("lhs", "rhs", "out", "factor", "saved", "result", "quo")
        super().arithmetic({key: r("."+key) for key in fields}, multiply)


def setup_programs():
    for module, name, expected in [
        ("GridSize", "pointSizeTicks", "pointSizeCharge ρ m n (pow2Ticks (m+ρ))"),
        ("GridSize", "sizesTicks", "sizeCharge h n (pointSizeTicks (types h) (2*h+2) n)"),
        ("GridSize", "gridOf", ".seq (sizes r) (gridMask r)"),
        ("GridLayout", "gridMask", ".seq (tables r) (Grid.filter fun x => r (.grid x))"),
        ("GridLayout", "alu", "⟨r .lhs,r .rhs,r .aout,r .factor,r .saved,r .result,r .quo⟩"),
    ]:
        assert " ".join(reader["body"](module, name)[1].split()) == expected, name

    sizes = flow.program("sizes", extra=interp.BUILDERS, arguments=(registers,))
    extra = {"GridLayout": "tables counts acceptTable powerTable build powEntry acceptEntry "
                           "coreCheck decodeType decodeSlot divLoop outChecks emit"}
    tables = flow.program("tables", extra=extra, arguments=(registers,))
    return sizes, tables


def simulate():
    sizes, tables = setup_programs()
    runs = 0
    for h in range(4):
        M, c, _, _ = dimensions(h, 0)
        D, B = interp.entries(h)
        # Use the actual size program on the empty core. For positive h
        # supply short widths to exercise both entry programs.
        for i in (0, 1, 3, 6, 10):
            m = TableMachine([], 2_000_000)
            initial = {"slot.core": [True]*h, ".size": [True]*i}
            m.stacks.update(initial)
            target = {k: v[:] for k, v in initial.items()}
            if h == 0:
                _, _, W, G = dimensions(h, i)
                m.run(sizes)
                target["slot.grid"] = [True]*G
                ticks = setup_ticks(h, i)
            else:
                W = i
                m.stacks["grid.Wd"] = [True]*(W+1)
                ticks = tables_ticks(h, W)
            m.run(tables)
            target.update({"grid.Wd": [True]*(W+1), "grid.Qc": [True]*M, "grid.Pc": [True]*c})
            for key, matrix in [("grid.Dt", D), ("grid.Bt", B)]:
                target[key] = [bool((matrix[q][p] >> j) & 1)
                               for p in range(c) for q in range(M) for j in range(W+1)]
            assert m.contents() == {k: v for k, v in target.items() if v}
            assert m.clock == ticks, (h, W, m.clock, ticks)
            runs += 1
    return runs


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(f"Matched {simulate()} table builds, including five complete empty-core setups.")
    for h in range(4):
        for n in (*range(h, h+6), 10**6):
            _, _, W, G = dimensions(h, n)
            assert (G, W+1) == interp.dimensions(h, n)[:2]
            assert setup_ticks(h, n) <= cost("sizesCost", h, n) + cost("tablesCost", W, h)
    print(f"Predicted setup at h=2, n=3 takes {setup_ticks(2, 3)} transitions.")
