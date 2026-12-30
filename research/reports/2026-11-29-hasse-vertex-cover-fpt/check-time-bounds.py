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
            # Numerical evaluation of the h=2 entry bounds needs 39.
            # Keep the original limit on expansion of symbolic powers.
            if not 0 <= power <= (64 if self.keys() <= {""} else 32):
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
        # Only the full-core identity uses u=n=h, with u^u left
        # explicit. This is parameter bounded precisely because n=h.
        if self == exponent == var("u"):
            return var("U")
        # For degree checks alone, powers depending only on core length
        # h count as parameters. Reject either a label or a width here.
        # H itself can occur, e.g. the determinant exponent uses orderCap.
        if all(set(key) <= {"h", "H"} for p in (self, exponent) for key in p):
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
    "SweepTime": "sweepCharge", "SweepGrowth": "sweepError",
    "RootSetup": "rootCharge", "ProductionGrowth": "setupError",
    "SuccessorDivide": "finishCellCost", "SuccessorBlock": "emitCost",
    "LevelCount": "countLevelCost prepareLevelCost countLevelTicks prepareLevelTicks", "DiscardBank": "discardCost",
    "BankSweep": "sweepTime", "CloseLevel": "releaseCost", "OperandTime": "operandCap",
    "ResumeOffsets": "digitCost testCost offsetScanCost", "OffsetTraversal": "offsetCharge",
    "ResumeShift": "traversalCost", "SignedOffsets": "shiftCost", "ShiftSweep": "callTime",
    "SlotReturn": "issueCost", "RecursiveCall": "descentCost", "SlotTraversal": "slotCharge",
    "InitialBank": "blockTime", "BankReturn": "bankTime", "BankClock": "frameCharge branchFactor",
    "Intervals": "types", "CoMoMParameterDegree": "degreeBound",
    "Sampling": "gridSize gridFactor", "BitBudget": "entryFactor bitFactor",
    "FrameWidth": "scale pairWidth",
    "GridSize": ("dblCost mulUCost points width pow2Cost typesCost slotsCost pointSizeCharge pointsCost "
                 "widthCost sizeCharge sizesCost gridOfCost"),
    "WidthBuilder": "Builder.finishCost", "UnaryPower": "advanceCost powerCost",
    "Scale": ("rows cols dimensionsCost sampleFactorCharge degreeCharge entryCharge "
              "sampleFactorFlowCost degreeFlowCost entryFlowCost "
              "scaleFlowCost scaleCost"),
    "GridFilter": "gridRoundCost Grid.filterCost",
    "MinorSweep": "Minor.splitCost testsCost Minor.roundCost Minor.minorsCost",
    "MinorBuild": ("entryCost Minor.columnCost Minor.buildCost checkCost rawCost augCost "
                   "augsCost"),
    "SweepMount": "cleanCost",
    "Points": "interpWidth interpWidthCost widthExp pointsExp Points.expl Points.gridFactor",
    "DotRead": "multiplicityCost originCost", "DotEntry": "Dot.entryCost",
    "DotTerm": "productCost weightCost Dot.termCost Dot.stepCost", "DotLoop": "sumCost Dot.cost",
    "DotTime": "entryCap major cap Dot.sizeCap Dot.factor", "BlockWindow": "exposeCost",
    "OffsetRank": "rankCost", "RowDotTime": "access rowFactor", "CellOperand": "extraCost",
    "SystemOperands": "levelWordCost positionCost finishCost",
    "SystemDet": "clearCost", "ConvolutionWord": "levelProductCost",
    "Determinant": "Det.stepCost Det.productCost signCost Det.termCost Det.detCost",
    "PopulationWord": "targetCost diffCost", "RowBranch": "branchCost",
    "ScaledTime": "sampleCap restCost scaledFactor", "OrdinaryTime": "ordinaryCap",
    "OffsetMatch": "copyDigitsCost matchCost shiftMatchCost", "OrdinaryRow": "slotCost",
    "MarkColumn": "keepCost compareCost markCost", "EmitPair": "pairCost",
    "SystemCount": "measureCost", "RecordBuild": "populateCost",
    "ScalarSolver": "pairFactor", "RecordTime": "traversalFactor",
    "GridLayout": ("buildCost powCost divCost Layout.decodeCost Layout.slotCost checksCost "
                   "coreCost Layout.emitCost acceptCost countsCost tablesCost gridMaskCost"),
    "Stages": "HasseCounting.width", "SystemTime": "orderCap SystemTables.factor",
    "BlockDecode": "splitCost decodeCost columnCost", "RowDecode": "Row.setupCost",
    "FindBlock": "findStepCost findCost", "ReadIndices": "saveCost",
    "IndexTime": "suspendCost indexCap indexFactor",
    "CoverFlow": ("interCost Cover.readCost bumpCost Cover.markCost Cover.pairCost rowCost "
                  "scanCost listCost Cover.initCost coverCost"),
    "CensusFlow": "Census.stepCost labelCost initCost censusCost",
    "CoreDispatch": "shortcutCost probeCost fullCost", "DispatchTime": "emptyBudget",
    "FullTime": "fullBudget fullFactor",
    "OrderSetup": "setupCost", "OrderLoop": "sweepCost", "Controller": "ordFactor",
}


def body(module, local):
    filename = module if module.startswith(("CoMoM", "VertexCover")) else "Hasse" + module
    text = Path(__file__).with_name(filename + ".lean").read_text(encoding="utf-8")
    (args, expr), = re.findall(
        rf"^(?:private )?(?:noncomputable )?def {re.escape(local)} (.+?) :=(.*(?:\n  .*)*)", text, re.M)
    return args, expr.strip()


def qualify(module, expr):
    # Bind unqualified references to their owner when costs share names.
    for name in SOURCES[module].split():
        if "." in name:
            local = name.split(".")[-1]
            expr = re.sub(rf"(?<!\.)\b{local}\b", name, expr)
    if module == "DotEntry":
        expr = re.sub(r"Layout\.(acceptCost|powCost)", r"\1", expr)
    if module == "DotTerm":
        expr = expr.replace("entryCost", "Dot.entryCost")
    if module == "DotLoop":
        expr = expr.replace("stepCost", "Dot.stepCost")
    if module == "IndexTime":
        expr = expr.replace("setupCost", "Row.setupCost")
    if module == "RowDotTime":
        expr = re.sub(r"(?<!\.)\b(sizeCap|factor)\b", r"Dot.\1", expr)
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
    "prepFactor": ("Scale", "cost scale", {
        "scaleCost (2*k)": "cost", "Reader.scale (2*k)": "scale"}),
    "emptyFactor": ("EmptyTime", "scale", {"Reader.scale (2*k)": "scale"}),
    "recursiveFactor": ("BankClock", "depth scale levels", {
        "(branchFactor (2*k))^(types (2*k))": "depth", "Reader.scale (2*k)": "scale",
        "b.factor k": "levels"}),
    "factor": ("SweepBound", "C scale B", {
        "Reader.countFactor k": "C", "Reader.scale (2*k)": "scale", "b k": "B"}),
    "cleanupFactor": ("SweepStage", "C", {"Reader.countFactor k": "C"}),
    "sweepFactor": ("SweepStage", "clean B sweep", {
        "cleanupFactor k": "clean", "factor P.multiplier k": "sweep", "P.multiplier k": "B"}),
    "lagFactor": ("SweepStage", "C scale", {
        "Reader.countFactor k": "C", "Reader.scale (2*k)": "scale"}),
    "pointFactor": ("SweepStage", "sweep lag", {"sweepFactor P k": "sweep", "lagFactor k": "lag"}),
    "pairedRoundFactor": ("PairedTime", "k grid point", {
        "Points.gridFactor k": "grid", "pointFactor pairedPrograms k": "point"}),
    "pairedFactor": ("PairedTime", "k round", {
        "Ctrl.ordFactor": "ordFactor", "(pairedRoundFactor k)": "round"}),
    "adaptiveRoundFactor": ("DispatchTime", "round", {"pairedRoundFactor k": "round"}),
    "adaptiveFactor": ("DispatchTime", "k round", {
        "Ctrl.ordFactor": "ordFactor", "(adaptiveRoundFactor k)": "round"}),
    "adaptiveBudget": ("CoreDispatch", "n orders", {
        "Loop.ordersCost I (adaptiveConsumer.roundCost I)": "orders"}),
}


def definitions():
    result = {}
    for module, names in SOURCES.items():
        for name in names.split():
            args, expr = body(module, name.split(".")[-1])
            params, = re.fullmatch(r"\(([\w ]+) : ℕ\)(?: : ℕ)?", args).groups()
            if name in result:
                raise ValueError(f"duplicate cost {name}")
            expr = qualify(module, expr)
            lines = re.split(r"\n  (?=\S)", expr) if expr.startswith("let ") else [expr]
            result[name] = params.split(), lines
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
    # Evaluate closed grid budgets exactly. With symbolic arguments the
    # parameter-only division and finite sum are for degree checks only.
    if name == "divCost":
        assert lines == ["(3*d+3) + ((x/d)*((d*(1+1)+d+2) + 1 + (3*d+3) + 1) + 1)"]
        if all(arg.keys() <= {""} for arg in args):
            x, d = (arg.get("", 0) for arg in args)
            return polynomial(3*d+4 + (x//d if d else 0)*(6*d+7))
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
        if all(arg.keys() <= {""} for arg in args):
            return sum((summand(polynomial(i)) for i in range(c.get("", 0)+1)), polynomial(0))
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


# Check the size bindings at the boundaries of the arithmetic fragment.
# In particular a polynomial in a free variable called n is insufficient
# evidence if a caller could have supplied the encoded length for n.
TABLE = "(List.ofFn fun i : Fin I.n => List.ofFn (I.ltTable i)).flatten"
TARGET = ("Nat.Primrec f ∧ ∀ (I : Input) (k : ℕ), hasCoverAtMost I k → "
          "Nonempty (TM2OutputsInTime M.tm ((encodeInput I).map M.inputAlphabet.symm) "
          "(some ((encodeCount (count I)).map M.outputAlphabet.symm)) "
          "(f k * ((encodeInput I).length + 1)^d))")
SIZE_BINDINGS = {
    ("VertexCoverFPTTarget", "encodeInput"): "List.replicate I.n true ++ [false] ++ " + TABLE,
    ("VertexCoverFPTTarget", "HasseCoverCountingFPT"): (
        "∃ M : TM2ComputableAux Bool Bool, ∃ (f : ℕ → ℕ) (d : ℕ), " + TARGET),
    ("FiniteTarget", "BooleanTime"): (
        "∃ M : TM2ComputableAux Bool Bool, (∀ i, Nonempty (M.tm.Γ i ≃ Bool)) ∧ ∃ f : ℕ → ℕ, " + TARGET),
    ("OutputTrace", "comparisonBits"): TABLE,
    ("OutputTrace", "start"): "slots (comparisonBits I) (List.replicate I.n true) [] []",
    ("SweepBound", "context"): "⟨(Exec.core I).length,I.n,Loop.roundCensus I j⟩",
    ("SweepBound", "width"): "Reader.pairWidth (Exec.core I).length I.n",
    ("SweepBound", "limit"): "Layout.points (Exec.core I).length I.n",
    ("PointEvaluation", "retained"): (
        "kept (gridBit (Exec.core I) (Fintype.card (Vertex I))) "
        "(Layout.points (Exec.core I).length (Fintype.card (Vertex I)))"),
    ("Scale", "prepTime"): "scaleCost (Exec.core I).length + 12 * width I",
    ("IndexTime", "indexFactor"): "indexCap (4*h+2) (types (2*h)) (orderCap h)",
    ("DotTime", "sizeCap"): "4*h+2 + types (2*h)",
    ("DotTime", "factor"): "2^14*(sizeCap h+2)^6",
    ("RowDotTime", "rowFactor"): "access (sizeCap h) (sizeCap h) 0 + factor h",
    ("ScaledTime", "scaledFactor"): "extraCost (Dot.sizeCap h) (Dot.sizeCap h) 1 + Dot.factor h",
    ("ScalarSolver", "pairFactor"): "markCost (4*h+2) (types (2*h)) + 11",
    ("RecordTime", "traversalFactor"): "measureCost (4*h+2) (types (2*h)) + populateCost (orderCap h) 1",
    ("SystemTime", "orderCap"): "HasseCounting.width (types (2*h)) (4*h+2)",
    ("SystemTime", "factor"): "2^14 * (Points.expl (orderCap h) + (orderCap h+1)^2)",
    ("SystemOperands", "finishCost"): (
        "Det.detCost n w + Det.detCost n w + (clearCost n w + (levelWordCost w l + positionCost w))"),
    ("DotTime", "budget"): ("LocalBudget.quadratic factor factor_prim (by "
                            "intro i j le unfold factor sizeCap types gcongr)"),
    ("RowDotTime", "rowBudget"): "LocalBudget.quadratic rowFactor rowFactor_prim rowFactor_mono",
    ("ScaledTime", "scaledBudget"): (
        "LocalBudget.quadratic scaledFactor scaledFactor_prim scaledFactor_mono"),
    ("ScalarSolver", "pairBudget"): (
        "(a.combine b).combine (LocalBudget.quadratic pairFactor pairFactor_prim pairFactor_mono)"),
    ("SystemTime", "budget"): "LocalBudget.quadratic factor factor_prim factor_mono",
    ("PairedEntry", "pairedRecords"): "indexedPrograms.scalars.records",
    ("RecordSolver", "RecordProgram.seeded"): "p.tables.seeded",
    ("SystemSolver", "TableProgram.seeded"): "p.cells.seeded",
    ("CellSolver", "CellProgram.seeded"): "p.operands.seeded",
    ("OperandSolver", "OperandPrograms.seeded"): "a.levels.seeded",
    ("LocalLevels", "LocalLevels.seeded"): "p.positive.complete.complete",
    ("OperandTime", "operandBudget"): (
        "let c := (operandTime_bound b).val ⟨operandTime b,c.factor,c.degree,c.prim,c.bound⟩"),
    ("OperandTime", "operandTime"): (
        "let h := (Exec.core I).length operandCap (4*h+2) (types (2*h)) (width I) I.n (b.time I)"),
    ("BankClock", "bankClock"): "(branchFactor h)^r * base",
    ("BankClock", "branchFactor"): (
        "frameCharge (4*h+2) (4*h+2 + types (2*h)) 1 1 (types (2*h)) 1 + 1"),
    ("PointReader", "countFactor"): "2^(2^4*(2*k+1)^2)",
    ("BankClock", "base"): "width I + b.time I + 1",
    ("BankClock", "recursiveTime"): (
        "bankClock (Exec.core I).length (b.base I) (types (Exec.core I).length) + 3"),
    ("EmptyTime", "emptyTime"): "4096 * (width I)^2 * (I.n+1)",
    ("SweepBound", "roundCost"): "Reader.readerCost (limit I) + cost (width I - 1) (limit I) B",
    ("SweepStage", "totalCost"): (
        "cleanCost (Exec.core I).length I.n + (P.prepTime I + roundCost I (P.solveTime I))"),
    ("CoreDispatch", "adaptiveInterpCost"): (
        "if (Exec.core I).length = 0 then shortcutCost I.n "
        "else if (Exec.core I).length = I.n then fullCost I.n "
        "else pairedInterpStage.cost I + probeCost I.n"),
}


# Follow the actual solver projections from indexedPrograms to LocalLevels.
# Compare full field assignments, including any continuation lines. In
# particular, a factor evaluated on I.n instead of the core is not constant.
LEVEL_FIELDS = {
    "WordBudget": (
        "time I := a.time I + b.time I",
        "factor k := a.factor k + b.factor k",
        "degree := max a.degree b.degree",
        "time I := f (Exec.core I).length * (width I - 1 + 2)^2",
        "factor k := f (2*k) * (8*Reader.scale (2*k)^3+2)^2",
        "degree := 6"),
    "IndexTime": ("time I := indexFactor (Exec.core I).length",
                  "degree := 0", "factor k := indexFactor (2*k)"),
    "RecordTime": ("time I := traversalFactor (Exec.core I).length * (b.time I + 1)",
                   "factor k := traversalFactor (2*k) * (b.factor k + 1)", "degree := b.degree"),
    "PairedEntry": ("ordinaryBudget := Dot.budget", "rightBudget := SystemTables.scaledBudget"),
    "IndexedSolver": ("ordinaryBudget := SystemTables.indexBudget.combine p.ordinaryBudget",
                      "rightBudget := (SystemTables.indexBudget.combine Dot.rowBudget).combine p.rightBudget"),
    "ScalarSolver": ("budget := SystemTables.pairBudget p.ordinaryBudget p.rightBudget",),
    "RecordSolver": ("budget := SystemTables.traversalBudget p.budget",),
    "SystemSolver": ("budget := p.budget.combine SystemTables.budget",),
    "CellSolver": ("budget := p.budget.combine Dot.budget",),
    "OperandSolver": ("budget := operandBudget a.budget",),
}


def check_bindings():
    for (module, name), expected in SIZE_BINDINGS.items():
        _, expr = body(module, name)
        if expr.split() != expected.split():
            raise ValueError(f"review size binding {module}.{name}: {expr}")
    for module, expected in LEVEL_FIELDS.items():
        text = Path(__file__).with_name(f"Hasse{module}.lean").read_text(encoding="utf-8")
        matches = re.findall(
            r"^  ((?:time I|factor k|degree|ordinaryBudget|rightBudget|budget) :=.*(?:\n   .*)*)",
            text, re.M)
        if tuple(" ".join(line.split()) for line in matches) != expected:
            raise ValueError(f"review local budget fields in {module}: {matches}")
    # Check the header and stack wiring alongside the cardinality identities.
    # The loop calls the unary label count "width" and the core count "size".
    # The layout reads those as Nv and H, respectively.
    fields = {
        "Ports": ("| .header => .take .source fun | some true => .put .size true (.jump .header) "
                  "| some false => .jump (.body entry) | none => .halt"),
        "Stage": ("[r .size ↦ unary (Exec.core I).length]) [r .width ↦ unary I.n])"
                  "[r .table ↦ comparisonBits I])[Wd ↦ unary w]"),
        "SweepMount": ("def loop : Loop.Reg → Bus | .width => .size | .table => .source "
                       "| .size => slot core | .census => slot counts | u => .work (.loop u) "
                       "def layout (u : Layout.Reg) : Bus := "
                       "if u = .H then loop .size else if u = .Nv then loop .width else"),
        "CoreDispatch": (".test (Odometer.emptyCode (loop .size)) unitCoefficient "
                         "(ifFull unitCoefficient pairedInterpolation)"),
        "CoreProbe": (".seq (cmpFlow (loop .size) (loop .width) (slot .a) (slot .b) (slot .z) "
                      "(· == .eq)) (.test (Odometer.popCode (slot .z)) yes no)"),
        "GridSize": ("(.seq (dropAll (r .S2)) (.seq (copyAll (r .Nv) (r (.grid .G)) (r .T)) "
                     "(put (r (.grid .G)) true)"),
        "WidthBuilder": ("(copyAll size a tmp) (put a true)) (mulU base save a b tmp)) "
                         "(copyAll b c tmp)) (mulU b save c d tmp)) (mulU d save b pw tmp))"),
        "FiniteTarget": "(encodeInput I).length = I.n + 1 + I.n * I.n := by",
        "Input": "Fintype.card (Vertex I) = I.n :=",
        "SweepStage": ("count := fun I => (Reader.retained I).length pwidth := width "
                       "flow := mounted P.prepare P.solve cost := totalCost P scratch := scratch"),
        "Evaluation": ("cost I := e.cost I + lagrangeCost (e.count I) (e.pwidth I) "
                       "(interpWidth I.n) scratch := e.scratch"),
        "LocalLevels": ("apply positiveOfLevels p.prepare p.kernel p.close b.recursiveTime "
                        "b.recursiveFactor (max 3 b.degree) b.recursiveFactor_prim b.recursive_bound"),
        "OperandSolver": "have hl : l ≤ I.n := (Nat.sub_le _ _).trans (ready.limit _)",
        "OperandTime": ("let pw : PolynomialCost width := ⟨_,3,Reader.width_primitive,"
                        "fun I _ hk => Reader.width_labels I hk⟩ "
                        "let pn : PolynomialCost (fun I => I.n) := by "
                        "refine ⟨_,1,Nat.Primrec.const 1,?_⟩"),
        "PairedRun": "def pairedPrograms : Programs := pairedRecords.seeded.complete.complete.programs",
        "PointSolver": "prepTime := prepTime solveTime := s.time prep := prepare_correct point := s.point "
                       "multiplier := fun k => prepFactor k + s.multiplier k",
        "DispatchTime": ("adaptiveBudget I ≤ adaptiveFactor k * 4 * (encodeInput I).length^4 ∧ "
                         "adaptiveBudget I ≤ adaptiveFactor k * 2 * ((encodeInput I).length+1)^4"),
        "InputClock": ("t ≤ C k * ((Exec.header input).1+1)^8 ∧ "
                       "81 * t ≤ C k * 256 * input.length^4 ∧ "
                       "2401 * t ≤ C k * 4096 * (input.length+1)^4"),
        "Points": "fun I => Layout.gridOfCost (Exec.core I).length I.n + p.cost I, p.scratch,",
    }
    for module, field in fields.items():
        text = Path(__file__).with_name(f"Hasse{module}.lean").read_text(encoding="utf-8")
        if " ".join(text.split()).count(field) != 1:
            raise ValueError(f"review size field in {module}: {field}")
    wrappers = ("PositiveSolver", "SuspendedSolver", "SeededSolver", "PointDispatch")
    for module in wrappers:
        text = Path(__file__).with_name(f"Hasse{module}.lean").read_text(encoding="utf-8")
        extra = " + 1" if module == "PointDispatch" else ""
        for lhs, rhs in (("time", "fun I => emptyTime I + s.time I" + extra),
                         ("multiplier", "fun k => emptyFactor k + s.multiplier k" + extra),
                         ("degree", "max 7 s.degree")):
            if re.findall(rf"^  {lhs} := (.*)$", text, re.M) != [rhs]:
                raise ValueError(f"review {module}.{lhs}")
    return len(SIZE_BINDINGS) + sum(map(len, LEVEL_FIELDS.values())) + len(fields) + 3*len(wrappers)


def check_sizes(defs, h, n):
    # These arguments are labels and core length, never encoded bits.
    # Check the widths before using them as weights for larger polynomials.
    degrees = {"scale": 0, "scaleCost": 0, "pairWidth": 3, "points": 1, "width": 1,
               "sizesCost": 1, "gridOfCost": 3, "cleanCost": 1,
               "interpWidth": 2, "interpWidthCost": 2}
    for name, degree in degrees.items():
        args = {"scale": (h,), "scaleCost": (h,), "interpWidth": (n,),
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
    c, d = var("c"), var("d")
    pair_bound = c+d + (evaluate(defs, "markCost", M, r)+11)*(w+2)**2
    # Condition on the single determinant bound at order T. As in
    # SystemTables.finish_bound the level counter is at most w.
    E = var("E")
    system_bound = 2**14*(E+(T+1)**2)*(w+2)**2
    finish_cap = (2*(2**12*E*(w+2)**2) + evaluate(defs, "clearCost", T, w)
                  + evaluate(defs, "levelWordCost", w, w) + evaluate(defs, "positionCost", w))
    return [cap-dot, cap-ordinary, cap-rest,
            pair_bound - evaluate(defs, "pairCost", M, r, w+1, c, d),
            system_bound - finish_cap,
            evaluate(defs, "extraCost", M, r, polynomial(1))*(w+2)**2 - extra,
            evaluate(defs, "access", M, r, polynomial(0))*(w+2)**2 - access,
            (measure+evaluate(defs, "populateCost", T, polynomial(1)))*(var("c")+1)
            - (measure+evaluate(defs, "populateCost", T, var("c")))]


def check_levels(defs, n, width, width_factor):
    """Check the local continuation before treating it as a degree-seven term.

    Only h and powers depending on h may occur in the seven local factors.
    Then use independent symbols for their upper bounds at h=2k. M, r and
    X=(M+1)^r similarly denote parameter bounds on the two dimensions and
    offset count. No value of either dimension is inferred from n.
    """
    factors = ("indexFactor", "Dot.factor", "rowFactor", "scaledFactor",
               "pairFactor", "traversalFactor", "SystemTables.factor")
    for name in (*factors, "branchFactor", "Points.gridFactor"):
        expr = evaluate(defs, name, var("h"))
        assert all(set(key) <= {"h", "H"} for key in expr), name
    index, dot, row, scaled, pair, traversal, system = map(var, "iDRYPTZ")
    M, r = var("M"), var("r")

    def costs(w, count):
        # Replace the truncated (width-1)+2 by width+2. The two decoders
        # run separately. Only the right side also reads the old row.
        q = (w+2)**2
        entry = (index + dot*q) + (index + (row+scaled)*q) + pair*q
        tables = traversal*(entry+1)
        operands = tables + (system+dot)*q
        return operands, evaluate(defs, "operandCap", M, r, w, count, operands)

    operands, levels = costs(width, n)
    # The bound propagates coefficients through sums and products.
    # Evaluate the same expression using width_factor for the width
    # and 1 for the active population.
    operand_factor, level_factor = costs(width_factor, polynomial(1))
    assert all("n" not in key for key in level_factor)
    T = var("u")+1
    frame = evaluate(defs, "frameCharge", M, var("S"), T, T, r, T)
    unit = polynomial(1)
    charge = evaluate(defs, "frameCharge", M, var("S"), unit, unit, r, unit)
    return levels, level_factor, [operand_factor*(n+1)**6-operands,
                                  level_factor*(n+1)**7-levels, charge*T-frame]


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


def check_prefix_windows(defs):
    """Sanity-check where the two finite prefix tests should stop.

    These are arithmetic checks, conditional on the earlier recorded
    grid clock and on the flow contracts. They do not simulate Lean.
    """
    def cost(name, *args):
        value = evaluate(defs, name, *map(polynomial, args))
        assert value.keys() <= {""}
        return value.get("", 0)

    # Even paying for the entire order sweep (without a consumer)
    # suffices to reach the first valid order for an edge and an isolated label.
    front = cost("ordersCost", 3, 2, 6, 0) + 9*9 + 9*3 + 27
    start = front + 1 + cost("typesCost", 2) + cost("slotsCost", 2)
    assert cost("probeCost", 2) == 50000-49989
    assert start + (2*11+2) + (2*6+2) < 49989 < 50000 < 2**17

    # The generic bound charges the last width for every doubling.
    # In the 16 passes here, charge each current width instead.
    actual_power = 1 + sum(cost("dblCost", 2**j)+1 for j in range(16)) + 16+2
    scale = cost("scaleCost", 0) - cost("pow2Cost", 16) + actual_power
    x = cost("scale", 0)
    assert cost("points", 0, 0) == 49 and x == 66283
    front = cost("ordersCost", 0, 0, 0, 0) + 27
    # 758147 is the isolated grid measurement in VERIFY-187, not a
    # fresh observation. The new run also includes layout cleanup.
    start = front + 758147 + cost("cleanCost", 0, 0) + scale
    square = start + 2 + 1 + cost("mulUCost", x, 1) + (2*x+2)
    assert square + 2 < 1700000 < x*x


def check_dispatch(defs, n):
    zero = polynomial(0)
    N, L = n+1, n*n+n+1
    cheap = evaluate(defs, "shortcutCost", n)
    assert cheap == 3*n*n+11
    _, _, orders, total = controller_parts(defs, zero, n, cheap)
    budget = evaluate(defs, "emptyBudget", n)
    assert total == evaluate(defs, "adaptiveBudget", n, orders) == budget
    assert budget.degree(n=1) == 5
    assert evaluate(defs, "points", zero, n) == n+49
    assert evaluate(defs, "pairWidth", zero, n) == 2329680994297496*N**3
    # The empty case takes precedence, so fullCost is used only at
    # positive label counts. Check its allowance at n+1, for n >= 0.
    full = evaluate(defs, "fullCost", N)
    probe = evaluate(defs, "probeCost", n)
    assert probe == 3*n+5 and full == 3*N*N+3*N+15
    k, grid, point = map(var, "kgp")
    _, consumer, orders, total = controller_parts(defs, 2*k, n, grid*N**3 + point*N**8 + 11*N**2)
    assert total == evaluate(defs, "adaptiveBudget", n, orders)
    old = evaluate(defs, "pairedRoundFactor", k, grid, point)
    per_round = evaluate(defs, "adaptiveRoundFactor", old)
    order_factor = evaluate(defs, "ordFactor", k, per_round)
    factor = evaluate(defs, "adaptiveFactor", k, per_round)
    # Check each allowance separately as well. Slack in the old round
    # must not hide an undercharge in the proof of the new branch.
    return [(per_round-old)*N**2 - cheap, (per_round-old)*N**2 - probe,
            (per_round-old)*(N+1)**2 - full, 285*N*L**2 - budget,
            (factor-order_factor)*N**2 - (total-orders), per_round*N**8 - consumer,
            order_factor*N**8 - orders, factor*N**8 - total]


def check_composition(defs, n):
    """Follow independent parameter factors from each local operand to halt.

    Assume monotonicity in h, the population and grid bounds, and the cap on
    recursion depth. Keep the source exponents at each multiplication.
    No parameter symbol below absorbs a factor of n or input length.
    """
    k, C, scale, setup, depth, grid = map(var, "kCsadg")
    N, L = n+1, n*n+n+1
    # At h=2k the point and grid-width exponents fit countFactor.
    limit = 16*(2*k+1)**2
    slack = [limit-evaluate(defs, key, 2*k) for key in ("pointsExp", "widthExp")]
    W = 8*scale**3
    width, count = W*N**3, C*N  # upper bounds on pair width and on grid size plus one
    # The same cubic width is exact with scale evaluated at the actual h.
    # Use a separate variable for the lower estimate, before replacing h by 2k.
    actual = var("z")
    slack.append(4*N**2*(8*actual**3*N**3)**2 - 256*actual**6*L**4)
    # The differences in the two length ratios are (n-1)^2 and (n-3)^2.
    for a, b, offset, root in [(3, 4, 0, 1), (7, 8, 1, 3)]:
        assert b*(L+offset) + 2*root*n == a*N**2 + n**2 + root**2
    levels, level_factor, local_slack = check_levels(defs, n, width, W)
    slack.extend(local_slack)
    recursive = depth*(width + levels + 1) + 3
    rec_bound = evaluate(defs, "recursiveFactor", depth, scale, level_factor)
    prep = setup + 12*width
    prep_bound = evaluate(defs, "prepFactor", setup, scale)
    empty = 4096*width**2*N
    empty_bound = evaluate(defs, "emptyFactor", scale)
    assert empty == empty_bound*N**7
    # Four wrappers each use emptyTime, with one extra dispatch test.
    solve = recursive + 4*empty + 1
    multiplier = prep_bound + rec_bound + 4*empty_bound + 1
    slack.extend([rec_bound*N**7 - recursive, prep_bound*N**3 - prep,
                  multiplier*N**7 - (prep+solve)])
    cleanup = 10*(C**2*N)**3
    clean_bound = evaluate(defs, "cleanupFactor", C)
    assert cleanup == clean_bound*N**3
    rounds = 128*count**2*width + count*solve
    rounds_bound = evaluate(defs, "factor", C, scale, multiplier)
    sweep = cleanup + prep + rounds
    sweep_bound = evaluate(defs, "sweepFactor", clean_bound, multiplier, rounds_bound)
    lag = 2**12*count**2*(width+count)**2
    lag_bound = evaluate(defs, "lagFactor", C, scale)
    point = evaluate(defs, "pointFactor", sweep_bound, lag_bound)
    slack.extend([rounds_bound*N**8-rounds, sweep_bound*N**8-sweep,
                  lag_bound*N**8-lag, point*N**8-(sweep+lag)])
    _, _, orders, total = controller_parts(defs, 2*k, n, grid*N**3 + sweep + lag + 11*N**2)
    assert total == evaluate(defs, "adaptiveBudget", n, orders)
    paired = evaluate(defs, "pairedRoundFactor", k, grid, point)
    f = evaluate(defs, "adaptiveFactor", k, evaluate(defs, "adaptiveRoundFactor", paired))
    assert all("n" not in key for key in f)
    assert total.degree(**{c: int(c == "n") for c in "kCsadgnQMrXiDRYPTZ"}) == 8
    return slack + [f*N**8-total, 4*f*L**4-total, 2*f*(L+1)**4-total]


def check_full_budget(defs):
    n = var("u")
    full = evaluate(defs, "fullCost", n)
    _, _, orders, total = controller_parts(defs, n, n, full)
    budget = evaluate(defs, "fullBudget", n)
    assert total == evaluate(defs, "adaptiveBudget", n, orders) == budget
    factor = evaluate(defs, "fullFactor", var("k"))
    assert factor == 51 + 238*var("Q")
    assert budget.degree(u=1, U=0) == 6 and budget.degree(u=0, U=1) == 1
    # Check each coefficient both outside the sweep and per trial.
    # Only after this step bound n^n by (2k)^(2k) using n=h<=2k.
    return [(51 + 238*var("U"))*(n*n+n+1)**3 - budget]


def check():
    if not __debug__:
        raise RuntimeError("enable Python assertions for the degree checks")
    bindings = check_bindings()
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
        slack.append(lag - 4*k**2*width**2)
        slack.append(2**12*(k+1)*(k+1)*(width+1)*(width+k+1) - lag)
    N, length = n+1, n*n+n+2
    slack.extend([length*length - N*N*N, 2*length - N*N, 2*N*N - length])
    check_sizes(defs, var("h"), n)
    slack.extend(check_entries(defs, w, M, r))
    slack.extend(check_controller(defs, var("h"), n))
    slack.extend(check_multiplier(defs, n))
    slack.extend(check_dispatch(defs, n))
    slack.extend(check_full_budget(defs))
    slack.extend(check_composition(defs, n))
    check_prefix_windows(defs)
    print(f"Checked {bindings} size bindings and fields. Empty core: 285(n+1)L². Full core: (51+238n^n)L³. "
          "Original pair width at h=n=0: 2329680994297496.")
    print(f"Analyzed {len(defs)} source definitions. Checked {len(slack)} polynomial differences "
          f"({sum(map(len, slack))} nonzero coefficients).")
    print("Composed all seven local factors through the paired tables, levels and controller. "
          "The final multiplier contains no label-count term.")
    print("Degrees in n+1: grid size 1, grid stage 3, pair width 3, output width 2, "
          "index 0, entries 6, determinants 6, levels 7, "
          "frame 7, empty 7, sweep 8, interpolation 8, cover 5, factorials 5, controller 8.")
    print("Joint recursive degree 1. Outside orders: 9n² + 9n + 27. "
          "Checked (n+1)^8 against (4L/3)^4 and (8(L+1)/7)^4. No Lean verification performed.")


if __name__ == "__main__":
    check()
