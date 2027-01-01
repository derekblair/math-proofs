"""Calculate both halt budgets on antichains and check the empty-core prices.

The original pair width is used only as an integer. The Boolean assembly
tests use short words. Only the adaptive program is run through halt.
"""
from functools import lru_cache
from math import factorial
from pathlib import Path
import re

import check_flow as flow
from check_grid import grid_interval
from check_interpolation import at, dimensions, lagrange_pair, records
from check_lagrange import cost, defs, nested, positive, reader
from check_outside_clock import check as adaptive_run, timing
from check_production import components
from check_segments import controllers, entry_store, word


def point(W, n, t):
    """Dispatch, assemble, divide two nonnegative operands and move."""
    return 4*W**2 + 76*W + 89 + n*(16*W**2 + 166*W + 154) + (9*W+15)*t


def check_price():
    for module, name, expected in [
        ("PointDispatch", "dispatch", "Flow.test (emptyCode core) emptySolve (.seq packCensus p)"),
        ("EmptyKernel", "emptySolve", ".seq buildTwo <| .seq (divFlow alu) (moveWord c total tmp)"),
        ("EmptyKernel", "emptyTicks", "Two.assembleCost w n t + (emptyDivisionTicks w n t + (2*(w+1)+2))"),
        ("PointSolver", "emptyDivisionTicks", "divCost w (decide (PointEval.Two.numerator "
         "(PointEval.Two.entries t) n < 0)) (decide ((n.factorial : ℤ) < 0))"),
        ("SignedDivide", "divCost", "(if sx then 4*(w+2) else 2*(w+2)) + "
         "(if sy then 4*(w+2) else 2*(w+2)) + 7*(w+2) + Div.ticks (w+1) (w+1)"),
    ]:
        assert " ".join(reader["body"](module, name)[1].split()) == expected, name
    w, n, t = map(reader["var"], "wnt")
    W = w+1
    assembly = reader["evaluate"](defs, "Two.assembleCost", w, n, t)
    division = 11*(W+1) + reader["evaluate"](defs, "Div.ticks", W, W)
    assert point(W, n, t) == 1 + assembly + division + 2*W+2


@lru_cache(None)
def assembly_program():
    # PointStack.step shadows OrderFilter.step. The loop reads one count bit.
    local = flow.definitions({"EmptyOperands": "seed strip assemble", "PointEvaluation": "cell",
                              "PointStack": "dotFlow prepare levels tick", "Pairs": "addInto binInto"})
    local["step"] = [], reader["body"]("PointStack", "step")[1], False
    local["tick"] = [], local["tick"][1], True
    assert reader["body"]("PointStack", "alu")[1] == "⟨a,b,c,d,e,f,g⟩"
    alu = dict(zip("lhs rhs out factor saved result quo".split(), "abcdefg", strict=True))
    return flow.program("assemble", local_defs=local, constants={"alu": alu})


def sample(n, t, W):
    """Compare the two-slot recurrence with convolution and the assembly code."""
    x = y = num = 1
    for level in range(1, n+1):
        num = t*x + (2*t+1)*y
        x, y = num + level*t*x, num + level*(2*t+1)*y
    den = factorial(n)
    value = at(records(0, (n,)), t)
    assert num == den*value and min(num, den) > 0
    # Include a sign bit and keep both replicated numerators representable.
    width = max(x, y, num, den, 2*t+1).bit_length()+1
    assert width < W
    m = flow.Machine([], cost("Two.assembleCost", width-1, n, t))
    keep = {"pairWidth": [True]*width}
    if n:
        keep["size"] = [True]*n
    m.stacks.update({key: bits[:] for key, bits in keep.items()}, point=[True]*t)
    m.run(assembly_program())
    assert m.clock == m.fuel
    assert m.contents() == dict(keep, total=word(width, num), den=word(width, den))
    ticks = (1 + cost("Two.assembleCost", W-1, n, t)
             + (11 + 2*(num < 0) + 2*(den < 0))*(W+1) + cost("Div.ticks", W, W) + 2*W+2)
    assert ticks == point(W, n, t)
    return value, ticks


class Outside(flow.Machine):
    """Check the unique call boundary, supplying its reconstructed coefficient."""

    def __init__(self, n, paired, coefficient):
        bits = flow.encode(n, set())
        super().__init__(bits, paired.total)
        ((self.first, index),) = paired.cuts
        assert index == 0
        self.entry = {k: v for k, v in entry_store(bits, [], [], (n,), 0).items() if v}
        self.result = word(n*n+2, coefficient)

    def run(self, tree):
        if tree[:2] != ("observe", "pairedInterpolation"):
            return super().run(tree)
        assert self.clock == self.first and self.contents() == self.entry
        self.observed["pairedInterpolation"].append(self.clock)
        self.stacks[".work.out"] = self.result[::-1]


def prices(n):
    """Use the two dimensions and the fact that every point survives."""
    G, W = n+49, 8*(66283*(n+1))**3
    S = G*(G+1)//2
    grid = 4*n**3 + 688*n**2 + 39572*n + 758147
    outside = (4*n**5 + 5*n**4 + 67*n**3 + 84*n**2 + 274*n + 314)//2
    solve = G*point(W, n, 0) + (9*W+15)*S
    width = 333893 + cost("Builder.finishCost", 66283, n)
    sweep = (9*W+16)*S + (11*W+26)*G + 3*W+7
    paired = outside + grid + solve + n+60 + width + sweep + positive(G, W, n*n+2)
    return paired, outside + 3*(n*n+1)+8


def predictions():
    for n in range(10):
        paired, adaptive = prices(n)
        yield f"Antichain n {n} paired {paired} adaptive {adaptive}."


def check_numerals():
    path = Path(__file__).with_name("HasseAntichainNumbers.lean")
    rows = re.findall(r"AntichainBudgets \(antichain (\d+)\) (\d+) (\d+) :=", path.read_text())
    if [tuple(map(int, row)) for row in rows] != [(n, *prices(n)) for n in range(6)]:
        raise ValueError("unexpected concrete antichain thresholds")


def compare(n):
    G, gw, W = dimensions(0, n)
    assert (G, gw, W) == (n+49, n+53, 8*(66283*(n+1))**3)
    grid, upper, failed = grid_interval(0, n, exact=True)
    assert grid == upper and not failed
    paired = timing(n, set())
    assert paired.core == []
    adaptive = timing(n, set(), adaptive=True).total
    S, clean, prepare, sweep, setup, _ = components(0, n)
    assert S == G*(G+1)//2 and clean == n+60 and setup == 0
    assert prepare == 333893 + cost("Builder.finishCost", 66283, n)
    assert sweep == (9*W+16)*S + (11*W+26)*G + 3*W+7
    solvers = G*point(W, n, 0) + (9*W+15)*S
    w = n*n+2
    reconstruction = positive(G, W, w)
    if n <= 5:
        samples = [sample(n, t, W) for t in range(1, G+1)]
        assert solvers == sum(ticks for _, ticks in samples)
        num, den = lagrange_pair([(t, v) for t, (v, _) in enumerate(samples, 1)], W)
        assert num == den and (den < 0) == (n % 4 in (1, 2))
        assert reconstruction == nested(G, W, w, num < 0, den < 0)
        assert adaptive_run(n, set()).total == adaptive
        m = Outside(n, paired, num//den)
        assert m.framed(controllers()[0]) and m.clock == m.fuel
        assert m.observed["pairedInterpolation"] == [m.first]
        assert m.contents() == {".output": flow.digits(factorial(n))}
    result = paired.total + grid + clean + prepare + sweep + solvers + reconstruction, adaptive
    assert result == prices(n)
    return result


def check_polynomial():
    """Expand the doubled local charges and compare every coefficient to Lean."""
    _, lag = reader["body"]("LagrangeFormula", "closedTicks")
    _, outside = reader["body"]("ZeroOutside", "zeroOutside")
    _, base = reader["body"]("ZeroSolver", "zeroBase")
    _, target = reader["body"]("AntichainPolynomial", "antichainPolynomial")
    assert lag.endswith(" / 2") and outside.endswith(" / 2")
    terms = {**defs,
             "rebuild": (["k", "W", "w", "s"], [lag.split("\n", 1)[1].removesuffix(" / 2")]),
             "outside": (["n"], [outside.removesuffix(" / 2")]),
             "base": (["W", "n"], [base]), "target": (["n"], [target])}

    def charge(name, *xs):
        return reader["evaluate"](terms, name, *map(reader["polynomial"], xs))

    n = reader["var"]("n")
    G, W = n+49, 8*(66283*(n+1))**3
    grid = 4*n**3 + 688*n**2 + 39572*n + 758147
    fixed = grid + n+60 + 333893 + charge("Builder.finishCost", 66283, n)
    twice = 2*fixed + charge("outside", n)
    twice += 2*G*charge("base", W, n) + (9*W+15)*G*(G+1)
    twice += charge("sweepCharge", 2*G, W, 2*G, G*(G+1)) + 3*W+7
    twice += charge("rebuild", G, W, n*n+2, 0)
    assert twice == charge("target", n)
    assert twice["n"*8] == 40*(8*66283**3)**2
    assert charge("rebuild", G, W, n*n+2, 2) == charge("rebuild", G, W, n*n+2, 0) + 8*(W+1)
    for size in [*range(33), *(10**6+i for i in range(4))]:
        paired, adaptive = prices(size)
        extra = 4*(8*(66283*(size+1))**3+1) if size % 4 in (1, 2) else 0
        assert 2*(paired-extra) == sum(c*size**len(k) for k, c in twice.items())
        assert 2*adaptive == 4*size**5 + 5*size**4 + 67*size**3 + 90*size**2 + 274*size + 336


def check_growth(times):
    """Remove the final sign surcharge and check all observed eighth differences."""
    scale = 8*66283**3
    row = [ticks - (4*(scale*(n+1)**3+1) if n % 4 in (1, 2) else 0)
           for n, ticks in enumerate(times)]
    for _ in range(8):
        row = [b-a for a, b in zip(row, row[1:])]
    # The point kernels contribute 16 and reconstruction contributes 4.
    assert set(row) == {factorial(8)*20*scale**2}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_price()
    check_numerals()
    check_polynomial()
    results = [compare(n) for n in range(33)]
    check_growth([paired for paired, _ in results])
    print(*predictions(), sep="\n")
    print("Checked 33 decompositions, 309 short assemblies, six paired boundaries and six adaptive halts.")
    print("Matched 25 eighth differences after removing the signed division surcharge.")
    print("Python predictions only for the paired machine. No original interpolation through halt.")
