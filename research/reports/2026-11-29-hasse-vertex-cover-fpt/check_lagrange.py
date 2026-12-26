"""Compare the exact Lagrange clock with a closed form, without running Lean.

Only the final stage has this clock. The mask, recursive solve, controller
and I/O are excluded. The two large integers used as widths stay integers.
"""
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
from runpy import run_path

import check_interpolation as interp

reader = run_path(str(Path(__file__).with_name("check-time-bounds.py")))
defs = reader["definitions"]()


def check_source():
    """Pin the branches and summation ranges outside the polynomial reader."""
    bodies = {
        "innerStepTicks": "(2*j+5) + (3*min (i+1) (j+1)+3 + "
                          "((if i = j then j+1 else readPointCost j Wp + mulWeightCost Wp) + 1))",
        "innerTicks": "(∑ j ∈ Finset.range k, (innerStepTicks Wp i j + 1)) + k + 2",
        "outerStepTicks": "readRecordCost i Wp + (oneWeightCost Wp + (innerTicks k Wp i + addTermCost Wp))",
        "outerTicks": "(∑ i ∈ Finset.range k, (outerStepTicks k Wp i + 1)) + k + 2",
        "finishTicks": "(6*Wp+6+Routines.divCost (Wp-1) sx sy) + (4*w+3) + (2*w+2) + "
                       "(Wp-w+1) + lagCleanupCost k Wp",
        "lagrangeTicks": "lagSetupCost k Wp + (outerTicks k Wp + finishTicks k Wp w sx sy)",
        "divCost": "(if sx then 4*(w+2) else 2*(w+2)) + (if sy then 4*(w+2) else 2*(w+2)) + "
                   "7*(w+2) + Div.ticks (w+1) (w+1)",
    }
    for name, text in bodies.items():
        module = "SignedDivide" if name == "divCost" else "Lagrange"
        _, expr = reader["body"](module, name)
        assert " ".join(expr.split()) == text, name


def polynomial_check():
    """Read the doubled polynomial from Lean and derive it from the local
    instruction charges, including the comparison lengths and diagonal.
    Shift k and W to avoid truncated subtractions in the polynomial reader.
    """
    args, body = reader["body"]("LagrangeFormula", "closedTicks")
    assert args == "(k W w : ℕ) (sx sy : Bool) : ℕ"
    signs, expr = body.split("\n", 1)
    assert signs == "let s := (if sx then 1 else 0) + (if sy then 1 else 0)"
    assert expr.endswith(" / 2")
    for module, name, expected in [
        ("LagrangeSigns", "denominatorNegative", "decide (k*(k-1)/2 % 2 = 1)"),
        ("LagrangeSigns", "positiveTicks", "closedTicks k W w (denominatorNegative k) (denominatorNegative k)"),
        ("ReconstructionTime", "reconstructionTicks",
         "Lagrange.positiveTicks (Reader.tableNodes h n).length (Reader.pairWidth h n) (Points.interpWidth n)"),
        ("RecordClock", "recordFlow", ".seq (Layout.gridOf layout) (mounted prepare pairedSample)"),
        ("RecordClock", "reconstruct", "Lagrange.lagrangeFlow lag (.work .wd) (.work .out)"),
    ]:
        assert " ".join(reader["body"](module, name)[1].split()) == expected, name
    source = {**defs, "twice": (["k", "W", "w", "s"], [expr.removesuffix(" / 2")])}
    var, constant = reader["var"], reader["polynomial"]
    w, s = var("w"), var("s")
    W = w + var("x") + 1

    def charge(name, *args):
        return reader["evaluate"](source, name, *args)

    for k in (constant(0), var("a")+1):
        setup = charge("lagSetupCost", k, W)
        finish = (6*W+6 + (11+2*s)*(W+1) + charge("Div.ticks", W, W)
                  + 6*w+5 + (W-w+1) + charge("lagCleanupCost", k, W))
        twice = 2*(setup+finish+k+2)
        if k:
            # The sum of any affine read charge at 0,...,k-1 is k
            # times the average at the endpoints. Each inner index is
            # charged off-diagonal exactly k-1 times.
            def twice_reads(name):
                return k*(charge(name, constant(0), W) + charge(name, k-1, W))

            twice += twice_reads("readRecordCost")
            twice += 2*k*(charge("oneWeightCost", W)+charge("addTermCost", W)+1)
            twice += 2*k*(k+2 + k*(k-1)+10*k)
            twice += k*(k+1)*(2*k+1)  # six times the sum of squares
            twice += k*(k+1)  # diagonal drops
            twice += (k-1)*(twice_reads("readPointCost")+2*k*charge("mulWeightCost", W))
        assert charge("twice", k, W, w, s) == twice


@lru_cache(None)
def cost(name, *args):
    result = reader["evaluate"](defs, name, *map(reader["polynomial"], args))
    assert result.keys() <= {""}
    return result.get("", 0)


def nested(k, W, w, sx, sy):
    total = cost("lagSetupCost", k, W)
    for i in range(k):
        total += cost("readRecordCost", i, W) + cost("oneWeightCost", W)
        for j in range(k):
            branch = j+1 if i == j else cost("readPointCost", j, W) + cost("mulWeightCost", W)
            total += 2*j+5 + 3*min(i+1, j+1)+3 + branch+1 + 1
        total += k+2 + cost("addTermCost", W) + 1
    total += k+2
    div = ((4 if sx else 2)+(4 if sy else 2)+7)*(W+1) + cost("Div.ticks", W, W)
    return total + 6*W+6+div + 4*w+3 + 2*w+2 + W-w+1 + cost("lagCleanupCost", k, W)


def closed(k, W, w, sx, sy):
    """Each j is read k-1 times inside, and once outside. The summed
    comparison lengths are the sum of k squares by counting level sets.
    """
    assert W >= 1 and 0 <= w <= W
    tri = k*(k-1)//2
    squares = k*(k+1)*(2*k+1)//6
    s = sx+sy
    ends = 4*W**2 + (43+2*s+2*k)*W + 5*w + 44+2*s+4*k
    outer = (6*W+5)*tri + k*(10*W**2+113*W+98) + k+2
    inner = k*(2*tri+10*k) + 3*squares + k*(k+2)
    diagonal = tri+k
    others = (k-1)*((6*W+3)*tri + k*(4*W**2+57*W+49))
    return ends + outer + inner + diagonal + others


def positive(k, W, w):
    # Every unordered pair contributes one negative difference to the
    # denominator. For positive common denominator and result, N has its sign.
    negative = bool(k*(k-1)//2 % 2)
    return closed(k, W, w, negative, negative)


def predictions():
    """Compare full decimal clocks in the Lean execution log. On the large
    grids Python checks the omitted point by testing all minor polynomials.
    """
    for h, sizes in [(0, range(6)), (2, range(2, 6))]:
        missing = interp.rejected(h)
        for n in sizes:
            G, _, width = interp.dimensions(h, n)
            assert all(1 <= t <= G for t in missing)
            k = G-len(missing)
            ticks = positive(k, width, n*n+2)
            assert 4*k*k*width**2 <= ticks <= cost("lagrangeCost", k, width, n*n+2)
            yield f"Reconstruction h {h} n {n} retained {k} ticks {ticks}."


def check_signs():
    """Change the order of distinct, nonconsecutive nodes. Include a
    polynomial with negative samples and a separate zero-result control.
    """
    cases = 0
    for k in range(1, 7):
        nodes = tuple(range(1, 2*k, 2))
        for ts in permutations(nodes):
            for value in (0, 3):
                points = [(t, value - (t if k > 1 else 0)) for t in ts]
                num, den = interp.lagrange_pair(points, 256)
                negative = bool(k*(k-1)//2 % 2)
                assert num == value*den and (den < 0) == negative
                assert (num < 0) == (value > 0 and negative)
                actual = nested(k, 256, 8, num < 0, den < 0)
                assert (actual == positive(k, 256, 8)) == (value > 0 or not negative)
                cases += 1
    print(f"Checked {cases} unreduced pairs with permuted nodes and positive or zero output.")


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_source()
    polynomial_check()
    print("Matched the Lean polynomial to the loop charges for zero and positive record counts.")
    check_signs()
    seen = 0
    for k, W, sx, sy in product(range(13), (1, 2, 7, 24, 40, 44, 129), range(2), range(2)):
        for w in sorted({0, 1, W//2, W-1, W}):
            t = closed(k, W, w, sx, sy)
            assert t == nested(k, W, w, sx, sy)
            assert 4*k*k*W*W <= t <= cost("lagrangeCost", k, W, w)
            seen += 1
    print(f"Matched {seen} nested clocks to the closed form and checked both bounds.")
    for args, expected in [((2, 24, 8), 28576), ((3, 44, 8), 147857), ((4, 40, 11), 201957)]:
        ticks = positive(*args)
        assert ticks == expected
        print(f"{args} positive result: {ticks} transitions, budget {cost('lagrangeCost', *args)}.")
    assert len(list(predictions())) == 10
    G, _, width = interp.dimensions(2, 3)
    missing = interp.rejected(2)
    assert missing == {1}
    k = G - len(missing)
    t = positive(k, width, 11)
    assert 4*k*k*width**2 <= t <= cost("lagrangeCost", k, width, 11)
    print(f"Original three-label Lagrange stage only, k={k}, width has {width.bit_length()} bits.")
    print(f"Computed {t.bit_length()}-bit clock, {len(str(t))} decimal digits, starts {str(t)[:16]}.")


if __name__ == "__main__":
    check()
