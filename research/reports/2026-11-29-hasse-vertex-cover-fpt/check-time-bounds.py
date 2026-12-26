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
        # All variable exponents in the selected budgets must occur on
        # this parameter-only box. Treat its size as an independent symbol.
        if self == var("M")+1 and exponent == var("r"):
            return var("X")
        raise ValueError(f"unexpected power {self} ^ {exponent}")

    def degree(self, **weights):
        return max(sum(weights[x] for x in key) for key in self)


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
    "Records": "Records.readCost", "GridSize": "dblCost", "Pairs": "pairMulCost pairAddCost",
    "Lagrange": ("readPointCost mulWeightCost lagInnerCost lagInnerLoopCost readRecordCost "
                 "oneWeightCost addTermCost lagOuterCost lagOuterLoopCost lagSetupCost "
                 "lagCleanupCost lagDivCost lagFinishCost lagrangeCost"),
    "PointReader": "readerCost", "SampleSweep": "overhead", "SampleRound": "cost",
    "SuccessorDivide": "finishCellCost", "SuccessorBlock": "emitCost",
    "LevelCount": "countLevelCost prepareLevelCost", "DiscardBank": "discardCost",
    "BankSweep": "sweepTime", "CloseLevel": "releaseCost", "OperandTime": "operandCap",
    "ResumeOffsets": "digitCost testCost offsetScanCost", "OffsetTraversal": "offsetCharge",
    "ResumeShift": "traversalCost", "SignedOffsets": "shiftCost", "ShiftSweep": "callTime",
    "SlotReturn": "issueCost", "RecursiveCall": "descentCost", "SlotTraversal": "slotCharge",
    "InitialBank": "blockTime", "BankReturn": "bankTime", "BankClock": "frameCharge",
}


def definitions():
    result = {}
    for module, names in SOURCES.items():
        text = Path(__file__).with_name(f"Hasse{module}.lean").read_text(encoding="utf-8")
        for name in names.split():
            local = name.split(".")[-1]
            (args, body), = re.findall(
                rf"^def {local} \(([\w ]+) : ℕ\)(?: : ℕ)? :=(.*(?:\n  .*)*)", text, re.M)
            # In operandCap the two let bindings and final expression are
            # indented two spaces. Wrapped expressions are indented further.
            result[name] = args.split(), re.split(r"\n  (?=\S)", body.strip())
    return result


def evaluate(defs, name, *args):
    params, lines = defs[name]
    env = dict(zip(params, args, strict=True))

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
                rhs = parse(priority[op] + 1)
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
    print(f"Expanded {len(defs)} source definitions. Checked {len(slack)} polynomial differences "
          f"({sum(map(len, slack))} nonzero coefficients).")
    print("Degrees in n+1: levels 7, frame 7, empty 7, sweep 8, interpolation 8. "
          "Joint recursive degree 1. No Lean verification performed.")


if __name__ == "__main__":
    check()
