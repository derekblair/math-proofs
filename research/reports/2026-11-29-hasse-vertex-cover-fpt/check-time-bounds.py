"""Expand selected PR 187 cost expressions as polynomials, without invoking Lean.

The reader accepts only the arithmetic fragment used by the listed definitions.
It does not check any trace, reachability hypothesis or Lean proof.
"""
from collections import defaultdict
from pathlib import Path
import re


class Poly(dict):
    """Sparse integer coefficients indexed by sorted strings of variable names."""

    def __add__(self, other):
        result = Poly(self)
        for key, value in polynomial(other).items():
            result[key] = result.get(key, 0) + value
            if not result[key]:
                del result[key]
        return result

    __radd__ = __add__

    def __mul__(self, other):
        result = defaultdict(int)
        for a, x in self.items():
            for b, y in polynomial(other).items():
                result["".join(sorted(a + b))] += x * y
        return Poly(result)

    __rmul__ = __mul__

    def __sub__(self, other):
        # A coefficientwise check is sufficient. Reject any subtraction
        # where truncation in the naturals could change the result.
        result = self + (-1)*polynomial(other)
        if any(v < 0 for v in result.values()):
            raise ValueError(f"negative coefficient in {self} minus {other}")
        return result

    def __pow__(self, exponent):
        exponent = polynomial(exponent)
        if not exponent or exponent.keys() == {""}:
            power = exponent.get("", 0)
            if not 0 <= power <= 32:
                raise ValueError(f"unexpected literal exponent {power}")
            result = polynomial(1)
            for _ in range(power):
                result *= self
            return result
        # Keep the offset box as a symbol in the coefficient checks.
        if self == var("M")+1 and exponent == var("r"):
            return var("X")
        # In the controller certificate the order loop and its bound
        # share exactly this power, including the case 0^0 = 1.
        if self == exponent == 2*var("k"):
            return var("Q")
        # For degree checks alone, powers depending only on core length
        # h count as parameters. Reject either a label or a width here.
        if all(set(key) <= {"h"} for p in (self, exponent) for key in p):
            return var("H")
        raise ValueError(f"unexpected power {self} ^ {exponent}")

    def degree(self, **weights):
        return max((sum(weights[x] for x in key) for key in self), default=0)


def var(letter):
    return Poly({letter: 1})


def polynomial(n):
    return n if isinstance(n, Poly) else Poly({"": n}) if n else Poly()


# Explicit aliases distinguish e.g. the two tick counts and the different
# meanings of level, emit and step in the two solvers.
SOURCES = {
    "TimesTrace": "Mul.ticks", "DivideTrace": "Div.ticks", "ALU": "mulCost",
    "PointEvaluation": "cellCost", "PointStack": "dotCost stepCost prepCost",
    "EmptyOperands": "Two.assembleCost", "EmptyKernel": "emptyCost",
    "Records": "Records.readCost", "Pairs": "pairMulCost pairAddCost",
    "Lagrange": ("readPointCost mulWeightCost lagInnerCost lagInnerLoopCost readRecordCost "
                 "oneWeightCost addTermCost lagOuterCost lagOuterLoopCost lagSetupCost "
                 "lagCleanupCost lagDivCost lagFinishCost lagrangeCost"),
    "PointReader": "readerCost countFactor", "SampleSweep": "overhead", "SampleRound": "cost",
    "SuccessorDivide": "finishCellCost", "SuccessorBlock": "emitCost",
    "LevelCount": "countLevelCost prepareLevelCost", "DiscardBank": "discardCost",
    "BankSweep": "sweepTime", "CloseLevel": "releaseCost", "OperandTime": "operandCap",
    "ResumeOffsets": "digitCost testCost offsetScanCost", "OffsetTraversal": "offsetCharge",
    "ResumeShift": "traversalCost", "SignedOffsets": "shiftCost", "ShiftSweep": "callTime",
    "SlotReturn": "issueCost", "RecursiveCall": "descentCost", "SlotTraversal": "slotCharge",
    "InitialBank": "blockTime", "BankReturn": "bankTime", "BankClock": "frameCharge",
    "Intervals": "types", "CoMoMParameterDegree": "degreeBound",
    "Sampling": "gridSize gridFactor", "BitBudget": "entryFactor bitFactor",
    "FrameWidth": "scale pairWidth",
    "GridSize": ("dblCost mulUCost points width pow2Cost typesCost slotsCost pointsCost "
                 "widthCost sizesCost gridOfCost"),
    "WidthBuilder": "Builder.finishCost",
    "GridFilter": "gridRoundCost Grid.filterCost",
    "MinorSweep": "Minor.splitCost testsCost Minor.roundCost Minor.minorsCost",
    "MinorBuild": ("entryCost Minor.columnCost Minor.buildCost checkCost rawCost augCost "
                   "augsCost"),
    "SweepMount": "cleanCost", "Points": "interpWidth interpWidthCost",
    "DotRead": "multiplicityCost originCost", "DotTerm": "productCost",
    "DotTime": "entryCap major cap", "BlockWindow": "exposeCost",
    "OffsetRank": "rankCost", "RowDotTime": "access", "CellOperand": "extraCost",
    "SystemOperands": "levelWordCost positionCost finishCost",
    "SystemDet": "clearCost", "ConvolutionWord": "levelProductCost",
    "Determinant": "Det.stepCost Det.productCost signCost Det.termCost Det.detCost",
    "PopulationWord": "targetCost diffCost", "RowBranch": "branchCost",
    "ScaledTime": "sampleCap restCost", "OrdinaryTime": "ordinaryCap",
    "OffsetMatch": "copyDigitsCost matchCost shiftMatchCost", "OrdinaryRow": "slotCost",
    "MarkColumn": "keepCost compareCost markCost", "EmitPair": "pairCost",
    "SystemCount": "measureCost", "RecordBuild": "populateCost",
    "GridLayout": ("buildCost powCost divCost Layout.decodeCost Layout.slotCost checksCost "
                   "coreCost Layout.emitCost acceptCost countsCost tablesCost gridMaskCost"),
    "Stages": "HasseCounting.width", "SystemTime": "orderCap",
    "BlockDecode": "splitCost decodeCost columnCost", "RowDecode": "Row.setupCost",
    "FindBlock": "findStepCost findCost", "ReadIndices": "saveCost",
    "IndexTime": "suspendCost indexCap indexFactor",
    "CoverFlow": ("interCost Cover.readCost bumpCost Cover.markCost Cover.pairCost rowCost "
                  "scanCost listCost Cover.initCost coverCost"),
    "CensusFlow": "Census.stepCost labelCost initCost censusCost",
    "OrderSetup": "setupCost", "OrderLoop": "sweepCost", "Controller": "ordFactor",
}


def body(module, local):
    filename = module if module.startswith("CoMoM") else "Hasse" + module
    text = Path(__file__).with_name(filename + ".lean").read_text(encoding="utf-8")
    (args, expr), = re.findall(
        rf"^(?:private )?(?:noncomputable )?def {local} (.+?) :=(.*(?:\n  .*)*)", text, re.M)
    return args, expr.strip()


def qualify(module, expr):
    # Bind unqualified references to their owner when costs share names.
    for name in SOURCES[module].split():
        if "." in name:
            local = name.split(".")[-1]
            expr = re.sub(rf"(?<!\.)\b{local}\b", name, expr)
    if module == "IndexTime":
        expr = expr.replace("setupCost", "Row.setupCost")
    expr = re.sub(r"\bDot\.(multiplicityCost|productCost)\b", r"\1", expr)
    expr = re.sub(r"\bLayout\.(buildCost|mulUCost|width)\b", r"\1", expr)
    return re.sub(r"(?<!\.)\breadCost\b", "Records.readCost", expr)


# Projections of the controller data. Replace only these exact subexpressions.
# Every other token must still belong to the arithmetic fragment below.
VIEWS = {
    "termCost": ("Stage", "n h w interp", {"d.cost I": "interp", "d.width I.n": "w"}),
    "roundCostOf": ("Consumer", "w term", {"d.cost I": "term", "d.width I.n": "w"}),
    "preCostOf": ("Consumer", "w wc", {"d.widthCost I.n": "wc", "d.width I.n": "w"}),
    "postCostOf": ("Consumer", "w", {"d.width I.n": "w"}),
    "bodyCost": ("OrderLoop", "n h S ck", {}),
    "ordersCost": ("OrderLoop", "n h S ck", {"bodyCost I ck": "(bodyCost n h S ck)"}),
    "controller": ("Controller", "n w pre orders post", {
        "c.preCost I": "pre", "ordersCost I (c.roundCost I)": "orders",
        "c.postCost I": "post", "(comparisonBits I).length": "(n*n)",
        "(enc (c.width I.n) ((Exec.total I).num.toNat)).length": "w"}),
    "pairedRoundFactor": ("PairedTime", "k grid point", {
        "Points.gridFactor k": "grid", "pointFactor pairedPrograms k": "point"}),
    "pairedFactor": ("PairedTime", "k round", {
        "Ctrl.ordFactor": "ordFactor", "(pairedRoundFactor k)": "round"}),
}


def definitions():
    result = {}
    for module, names in SOURCES.items():
        for name in names.split():
            args, expr = body(module, name.split(".")[-1])
            params, = re.fullmatch(r"\(([\w ]+) : ℕ\)(?: : ℕ)?", args).groups()
            if name in result:
                raise ValueError(f"duplicate cost {name}")
            result[name] = params.split(), re.split(r"\n  (?=\S)", qualify(module, expr))
    for name, (module, params, replacements) in VIEWS.items():
        _, expr = body(module, "cost" if name == "controller" else name)
        for key, value in replacements.items():
            if key not in expr:
                raise ValueError(f"missing {key} in {name}")
            expr = expr.replace(key, value)
        expr = expr.replace("(ids (Exec.core I)).sum", "S").replace("(Exec.core I).length", "h")
        expr = expr.replace("I.n", "n").replace("Cover.coverCost", "coverCost")
        result[name] = params.split(), [expr.replace("Census.censusCost", "censusCost")]
    return result


def evaluate(defs, name, *args):
    params, lines = defs[name]
    env = dict(zip(params, args, strict=True))
    # These exceptions are used only by check_sizes and check_entries
    # to measure degrees, never for polynomial difference certificates.
    # The division and the length of the finite sum depend only on h.
    if name == "divCost":
        assert lines == ["(3*d+3) + ((x/d)*((d*(1+1)+d+2) + 1 + (3*d+3) + 1) + 1)"]
        assert all(set(key) <= {"h"} for arg in args for key in arg)
        return var("H")
    if name == "testsCost":
        assert lines == ["∑ n ∈ Finset.range (c+1), (rawCost n M c W + augsCost M n M c W)"]
        M, c, W = args
        assert all(set(key) <= {"h"} for arg in (M, c) for key in arg)
        # Separate order zero from positive orders to handle m-1 in detCost.
        def summand(m):
            return (evaluate(defs, "rawCost", m, M, c, W)
                    + evaluate(defs, "augsCost", M, m, M, c, W))
        return summand(polynomial(0)) + c*summand(var("h")+1)
    if name == "Det.detCost" and not env["m"]:
        line, = lines
        assert line.count("(m-1)") == 1
        lines = [line.replace("(m-1)", "0")]

    def expression(line):
        tokens = re.findall(r"[\w.]+|\S", line)[::-1]

        def atom():
            token = tokens.pop()
            if token == "(":
                value = parse()
                if tokens.pop() != ")":
                    raise ValueError(line)
                return value
            if token.isdecimal():
                return polynomial(int(token))
            if token in env:
                return env[token]
            return evaluate(defs, token, *(atom() for _ in defs[token][0]))

        def parse(minimum=0):
            priority = {"+": 1, "-": 1, "*": 2, "^": 3}
            value = atom()
            while tokens and priority.get(tokens[-1], -1) >= minimum:
                op = tokens.pop()
                rhs = parse(priority[op] + (op != "^"))
                value = {"+": Poly.__add__, "-": Poly.__sub__, "*": Poly.__mul__,
                         "^": Poly.__pow__}[op](value, rhs)
            return value

        value = parse()
        if tokens:
            raise ValueError(f"unconsumed tokens in {line}")
        return value

    for line in lines[:-1]:
        key, rhs = line.split(" := ")
        if not key.startswith("let "):
            raise ValueError(line)
        env[key[4:]] = expression(rhs)
    return expression(lines[-1])


def check_sizes(defs, h, n):
    # These arguments are labels and core length, never encoded bits.
    # Check the widths before using them as weights for larger polynomials.
    degrees = {"scale": 0, "pairWidth": 3, "points": 1, "width": 1,
               "sizesCost": 1, "gridOfCost": 3, "cleanCost": 1,
               "interpWidth": 2, "interpWidthCost": 2, "indexFactor": 0}
    for name, degree in degrees.items():
        args = {"scale": (h,), "indexFactor": (h,), "interpWidth": (n,),
                "interpWidthCost": (n,)}.get(name, (h, n))
        assert evaluate(defs, name, *args).degree(h=0, H=0, n=1) == degree, name
    build = evaluate(defs, "Builder.finishCost", evaluate(defs, "scale", h), n)
    assert build.degree(h=0, H=0, n=1) == 3


def check_entries(defs, w, M, r):
    # T bounds dimension, slot count and multiplicities. The index
    # decoders depend only on h. The active population is at most n.
    T = var("T")
    cap = evaluate(defs, "cap", w, T)
    dot = evaluate(defs, "major", w, T)
    ordinary = evaluate(defs, "ordinaryCap", w, T)
    rest = evaluate(defs, "restCost", w, T)
    extra = evaluate(defs, "extraCost", M, r, w+1)
    access = evaluate(defs, "access", M, r, w)
    decoder = evaluate(defs, "indexFactor", var("h"))
    pair = evaluate(defs, "pairCost", M, r, w+1, decoder+ordinary, decoder+dot+access+rest+extra)
    measure = evaluate(defs, "measureCost", M, r)
    population = evaluate(defs, "populateCost", T, pair)
    finish = evaluate(defs, "finishCost", var("h")+1, w, var("n"))
    for p in [dot, ordinary, rest, pair, measure+population, finish]:
        assert p.degree(w=3, T=0, M=0, r=0, X=0, h=0, H=0, n=1) == 6
    return [cap-dot, cap-ordinary, cap-rest,
            evaluate(defs, "extraCost", M, r, polynomial(1))*(w+2)**2 - extra,
            evaluate(defs, "access", M, r, polynomial(0))*(w+2)**2 - access,
            (measure+evaluate(defs, "populateCost", T, polynomial(1)))*(var("c")+1)
            - (measure+evaluate(defs, "populateCost", T, var("c")))]


def controller_parts(defs, h, n, interp):
    w = evaluate(defs, "interpWidth", n)
    prep = evaluate(defs, "preCostOf", w, evaluate(defs, "interpWidthCost", n))
    post = evaluate(defs, "postCostOf", w)
    term = evaluate(defs, "termCost", n, h, w, interp)
    consumer = evaluate(defs, "roundCostOf", w, term)
    # Replace the sum of the h core label indices by n*h. Its degree
    # must be charged even though h and the number of orders are parameters.
    orders = evaluate(defs, "ordersCost", n, h, n*h, consumer)
    total = evaluate(defs, "controller", n, w, prep, orders, post) + (n+1) + (w+1)
    return term, consumer, orders, total


def check_controller(defs, h, n):
    interp = var("I")
    term, consumer, orders, total = controller_parts(defs, h, n, interp)
    assert total == orders + 9*n*n + 9*n + 27
    cover = evaluate(defs, "coverCost", n)
    assert cover.degree(n=1) == 5 and cover["nnnnn"] == 42
    assert (term-interp).degree(h=0, n=1) == 5
    assert total.degree(n=1, I=8, h=0, H=0) == 8
    assert total.degree(n=1, I=0, h=0, H=0) == 5
    assert total.degree(n=0, I=1, h=0, H=0) == 1
    N, L = n+1, n*n+n+1
    return [4*(h+1)**2*82*N**5 - (term-interp), 24*N**2 - (consumer-term),
            27*N**2 - (total-orders), 4*L**4 - N**8, 2*(L+1)**4 - N**8]


def check_multiplier(defs, n):
    # Substitute h = 2k after the monotonicity bound on core size and
    # h^h. Leave gridFactor and pointFactor as independent coefficients.
    k, grid, point = map(var, "kgp")
    N = n+1
    _, consumer, orders, total = controller_parts(defs, 2*k, n, grid*N**3 + point*N**8)
    per_round = evaluate(defs, "pairedRoundFactor", k, grid, point)
    order_factor = evaluate(defs, "ordFactor", k, per_round)
    factor = evaluate(defs, "pairedFactor", k, per_round)
    return [per_round*N**8 - consumer, order_factor*N**8 - orders, factor*N**8 - total]


def check():
    if not __debug__:
        raise RuntimeError("enable Python assertions for the degree checks")
    defs = definitions()
    # Regression values from the two small Lagrange runs in VERIFY-187.md.
    for args, expected in [((2, 24, 8), 37527), ((3, 44, 8), 186065)]:
        assert evaluate(defs, "lagrangeCost", *map(polynomial, args)) == polynomial(expected)
    M, r, S, w, n, t, c, B, k, G, u = map(var, "MrSwntcBkGu")
    # M, r, S and the offset box X are parameter bounded. The entry
    # allowance c is quadratic in the cubic width. B is one sample call.
    params = dict(M=0, r=0, S=0, X=0)
    levels = evaluate(defs, "operandCap", M, r, w, n, c)
    frame = evaluate(defs, "frameCharge", M, S, w, B, r, c)
    empty = evaluate(defs, "emptyCost", w, n, t)
    sweep = evaluate(defs, "readerCost", G) + evaluate(defs, "cost", w, G, B)
    # No degree increase under recursive composition. Check joint affinity
    # in width, child cost and local continuation, even when all grow.
    assert frame.degree(**params, w=1, B=1, c=1) == 1
    assert levels.degree(**params, w=3, n=1, c=6) == 7
    assert frame.degree(**params, w=3, B=7, c=7) == 7
    assert empty.degree(w=3, n=1, t=1) == 7
    assert sweep.degree(w=3, G=1, B=7) == 8

    # The cost expressions above have nonnegative coefficients. For w<W
    # and t≤W, maximize them at w=W-1, t=W. Keep n independent of W.
    W = w+1
    slack = [4096*W*W*(n+1) - evaluate(defs, "emptyCost", w, n, W),
             128*(G+1)*(G+1)*(w+1) + G*B - sweep]
    # Cover Wp≥1 and 0≤out≤Wp without truncated subtraction.
    for out, width in [(polynomial(0), u+1), (w+1, w+1+u)]:
        lag = evaluate(defs, "lagrangeCost", k, width, out)
        assert lag.degree(k=1, u=3, w=3) == 8
        slack.append(2**12*(k+1)*(k+1)*(width+1)*(width+k+1) - lag)
    N, length = n+1, n*n+n+2
    slack.extend([length*length - N*N*N, 2*length - N*N, 2*N*N - length])
    check_sizes(defs, var("h"), n)
    slack.extend(check_entries(defs, w, M, r))
    slack.extend(check_controller(defs, var("h"), n))
    slack.extend(check_multiplier(defs, n))
    print(f"Analyzed {len(defs)} source definitions. Checked {len(slack)} polynomial differences "
          f"({sum(map(len, slack))} nonzero coefficients).")
    print("Degrees in n+1: grid size 1, grid stage 3, pair width 3, output width 2, "
          "index 0, entries 6, determinants 6, levels 7, "
          "frame 7, empty 7, sweep 8, interpolation 8, cover 5, factorials 5, controller 8.")
    print("Joint recursive degree 1. Outside orders: 9n² + 9n + 27. "
          "Checked (n+1)^8 against 4L^4 and 2(L+1)^4. No Lean verification performed.")


if __name__ == "__main__":
    check()
