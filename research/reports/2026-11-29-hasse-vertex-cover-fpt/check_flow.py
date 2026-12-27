"""Interpret the small-core paths of PR 187 independently in Python.

Read the actual Flow expressions and unary Code trees, including the
branch and scratch-stack arguments. Model the register maps, matrix query
and arithmetic calls separately. No Lean terms are elaborated here. The
grid path stops in the power builder, before the expensive unary widths.
"""
from collections import defaultdict
from functools import lru_cache
from math import factorial
from pathlib import Path
import re


# Only these named definitions are in the expression language below.
# Section variables r become explicit parameters at the call sites.
FLOWS = {
    "UnaryFlow": "moveRun moveAll forkAll transferRun peekRun copyAll dropAll dropRun cmpFlow times "
                 "transferAll nth bumpFlow",
    "Odometer": "borrow refill decrement sweep start",
    "OffsetSweep": "guard",
    "OrderFilter": "countBit visit scan step pairs ordered",
    "CoreOrders": "orderSweep",
    "OrderSetup": "countAll setupFlow",
    "CoreOracle": "ask coreOracle",
    "CensusFlow": "mark fetch passStep pass typeFlow eqPass backPass lowPass labelStep "
                  "initCensus censusFlow",
    "CoverFlow": "query interStep interFlow readCount bumpBoth markFlow pairStep rowFlow "
                 "scanFlow listStep listFlow initFlow coverFlow",
    "OrderLoop": "body loopFlow frontFlow ordersFlow",
    "WordFlow": "moveWord copyWord zeroWord oneWord incrFlow mulByFlow factFlow runFactFlow "
                "factorialsFlow natWordFlow",
    "PointReader": "keep reader",
    "Stage": "addToFlow",
    "Points": "interpWidthFlow",
    "GridSize": "mulU dbl pow2U typesF slotsF pointsF sizes gridOf",
    "Controller": "bodyOf",
    "PairedController": "roundWith controllerWith pairedBody",
    "PairedRun": "pairedInterpolation",
    "CoreDispatch": "adaptiveBody adaptiveInterpolation unitCoefficient",
    "CoreProbe": "ifFull",
}
CODES = {
    "PointReader": "bitCode flagCode",
    "UnaryFlow": "put drop runCode allCode forkCode dropAllCode dropRunCode cmpCode timesCode peekCode",
    "MinorSweep": "topCode",
    "MinorBuild": "onesCode",
    "Odometer": "zeroTop unitTop running",
    "OffsetSweep": "popCode",
    "OrderFilter": "emptyCode",
}


@lru_cache(None)
def source(module):
    return Path(__file__).with_name(f"Hasse{module}.lean").read_text(encoding="utf-8")


def definitions(extra=()):
    result = {}
    for group in (FLOWS, CODES, dict(extra)):
        for module, names in group.items():
            for name in names.split():
                (args, body), = re.findall(
                    rf"^(?:private )?def {name}\b([^\n]*?) :=(.*(?:\n  .*)*)", source(module), re.M)
                params = re.findall(r"\(([\w' ]+) : ", args)
                if re.search(r"\br\b", body) and module in (
                        "CensusFlow", "CoverFlow", "OrderLoop", "GridSize", "GridLayout",
                        "MinorBuild", "MinorSweep", "Determinant"):
                    params.insert(0, "r")
                assert name not in result
                result[name] = (" ".join(params).split(), body.strip(), group is CODES)
    return result


def loop(key):
    return {".width": ".size", ".table": ".source", ".size": "slot.core",
            ".census": "slot.counts"}.get(key, "loop" + key)


def layout(key):
    return {".H": "slot.core", ".Nv": ".size", ".grid.G": "slot.grid"}.get(key, "grid" + key)


def tokens(text):
    return re.findall(r"[\w'.]+|:=|=>|==|!=|\S", text)[::-1]


def parse_code(text, env):
    """Read the finite take/put decision tree at one control label."""
    stream = tokens(text)

    def consume(expected):
        if stream.pop() != expected:
            raise ValueError(text)

    def value():
        word = stream.pop()
        if word == "(":
            if stream[-1] == ")":
                stream.pop()
                return None
            result = node()
            consume(")")
            return result
        return env.get(word, {"true": True, "false": False}.get(word, word))

    def node():
        op = stream.pop()
        if op == ".step":
            return value()
        if op == ".put":
            return op, value(), value(), value()
        if op == ".jump":
            return op, value()
        if op == ".halt":
            return op,
        if op == "res":
            test, target = env["res"]
            assert test in ("==", "!=") and target in (".eq", ".lt", ".gt")
            return (value() == target) == (test == "==")
        if op == ".body":
            consume("entry")
            return op
        if op != ".take":
            raise ValueError((op, text))
        key = value()
        consume("fun")
        choices = {}
        while len(choices) < 3:
            if stream[-1] == "|":
                stream.pop()
            tag = stream.pop()
            if tag == "some":
                pattern = stream.pop()
                matches = {"true": [True], "false": [False], "b": [False, True],
                           "_": [False, True]}[pattern]
            elif tag == "none":
                matches = [None]
            else:
                assert tag == "_"
                matches = [False, True, None]
            consume("=>")
            branch = node()
            for bit in matches:
                choices.setdefault(bit, branch)
        return op, key, choices

    result = node()
    if stream:
        raise ValueError((stream, text))
    return result


def program(entry, *, extra=(), primitives=(), arguments=(), local_defs=(), constants=None):
    """Resolve the parenthesized applications, let bindings and stack arguments."""
    defs = definitions(extra)
    # Names shared by different namespaces must be resolved in the
    # calling section. Explicit parameters include its section variables.
    defs.update(local_defs)
    unit = dict(zip(("lhs", "rhs", "out", "factor", "saved", "result", "quo"),
                    ("slot."+c for c in "abcdefg"), strict=True))
    assert "⟨slot a, slot b, slot c, slot d, slot e, slot f, slot g⟩" in source("SweepStage")

    def resolve(text, env):
        stream = tokens(text)

        def atom():
            word = stream.pop()
            if word == "<" and stream[-1] == "|":
                stream.pop()
                return call()
            if word == "(":
                expr = call()
                if stream.pop() != ")":
                    raise ValueError(text)
                return expr
            if word in env:
                return env[word]
            if constants and word in constants:
                return constants[word]
            if word in defs and not defs[word][0]:
                return expand(word, [])
            if word.startswith("u."):
                if isinstance(env["u"], tuple):
                    kind, registers = env["u"]
                    assert kind == "alu"
                    return registers(word[1:])
                return env["u"][word[2:]]
            return {"unit": unit, "loop": loop, "layout": layout, ".nop": (".nop",),
                    "true": True, "false": False}.get(word, word)

        def call():
            op = stream.pop()
            if op == "if":
                cond = atom()
                if not isinstance(cond, bool) or stream.pop() != "then":
                    raise ValueError(text)
                left = atom()
                if stream.pop() != "else":
                    raise ValueError(text)
                right = atom()
                return left if cond else right
            if op == "·":
                return stream.pop(), stream.pop()
            if op == "r" and stream[-1] == "∘":
                stream.pop()
                projection = stream.pop()
                if projection == "Reg.det":
                    return lambda key: env["r"](".det" + key)
                common = {".width", ".table", ".core"}
                if projection == "cenReg":
                    common.update({".word", ".size", ".census"})
                else:
                    assert projection == "coverReg"
                prefix = ".cen" if projection == "cenReg" else ".cover"
                return lambda key: env["r"](key if key in common else prefix+key)
            if op in ("r", "ρ", "loop"):
                return env.get(op, loop)(atom())
            if op in (".work", ".cover", ".grid", ".det"):
                return op + atom()
            if op == "slot":
                return "slot." + atom().lstrip(".")
            if op == "Flow.seq":
                op = ".seq"
            if not op.startswith("."):
                op = op.split(".")[-1]
            if op in defs:
                return expand(op, [atom() for _ in defs[op][0]])
            arity = {".seq": 2, ".test": 3, ".loop": 2, ".step": 1, "askTable": 6, "mulFlow": 1,
                     "readFlow": 1, "negFlow": 1, "tbl": 1, "alu": 1, "ptbl": 1,
                     "addFlow": 1, "gridMask": 1, "widthF": 1, "pairedReconstruction": 1}
            return op, *(atom() for _ in range(arity[op]))

        while stream[-1] == "let":
            stream.pop()
            key = stream.pop()
            assert stream.pop() == ":="
            env[key] = call()
        tree = call()
        if stream:
            raise ValueError((text, stream))
        return tree

    def expand(name, args):
        if name in primitives:
            return name, *args
        params, body, code = defs[name]
        env = dict(zip(params, args, strict=True))
        if code:
            tree = parse_code(body, env)
            return (".step", tree) if name in ("put", "drop") else tree
        tree = resolve(body, env)
        if name in ("unitCoefficient", "pairedInterpolation", "pow2U", "ordered"):
            return "observe", name, tree
        return tree

    return expand(entry, arguments)


class Cutoff(Exception):
    pass


class Machine:
    """Top is at the right of each Python list. Tests cost one tick, including exits."""

    def __init__(self, bits, fuel, stop_at_grid=False):
        self.stop_at_grid = stop_at_grid
        self.stacks = defaultdict(list)
        self.stacks[".source"] = bits[::-1]
        self.fuel = fuel
        self.clock = 0
        self.observed = defaultdict(list)

    def tick(self):
        if self.clock == self.fuel:
            raise Cutoff
        self.clock += 1

    def issue(self, tree):
        self.tick()
        bit = None
        while True:
            op, *args = tree
            if op == ".halt":
                return None
            if op == ".jump":
                return bit if args[0] == "b" else args[0]
            stack = self.stacks[args[0]]
            if op == ".take":
                bit = stack.pop() if stack else None
                tree = args[1][bit]
            else:
                assert op == ".put"
                stack.append(bit if args[1] == "b" else args[1])
                tree = args[2]

    def read(self, stack):
        self.tick()
        return stack.pop() if stack else None

    def query(self, row, width, addr, saved, table, result):
        # Row.query, including the final put in Odometer.askTable.
        assert not saved
        while self.read(row) is not None:
            while self.read(width) is not None:
                addr.append(True)
                saved.append(True)
            while self.read(saved) is not None:
                width.append(True)
        while self.read(addr) is not None:
            saved.append(table.pop())
        bit = table[-1]
        while (v := self.read(saved)) is not None:
            table.append(v)
            addr.append(True)
        while self.read(addr) is not None:
            pass
        self.tick()
        result.append(bit)

    def arithmetic(self, u, multiply):
        x, y, out, factor, saved, result, quo = [self.stacks[key] for key in u.values()]
        assert len(x) == len(y) and not any((out, factor, saved, result, quo))
        if not multiply:
            carry = 0
            while (a := self.read(x)) is not None:
                carry, digit = divmod(a + y.pop() + carry, 2)
                saved.append(bool(digit))
            while (bit := self.read(saved)) is not None:
                out.append(bit)
            return
        # MulPhase.load, zero, back, start, feed, rewind, clean.
        while (bit := self.read(x)) is not None:
            factor.append(bit)
        while (bit := self.read(y)) is not None:
            saved.append(bit)
            out.append(False)
        while (bit := self.read(saved)) is not None:
            y.append(bit)
        while (e := self.read(factor)) is not None:
            prev = carry = 0
            while (b := self.read(y)) is not None:
                saved.append(b)
                carry, digit = divmod(prev + (e and b) + carry, 2)
                prev = out.pop()
                result.append(bool(digit))
            while (bit := self.read(saved)) is not None:
                y.append(bit)
                out.append(result.pop())
        while self.read(y) is not None:
            pass

    def run(self, tree):
        op, *args = tree
        if op == ".seq":
            self.run(args[0])
            self.run(args[1])
        elif op == ".step":
            self.issue(args[0])
        elif op == ".test":
            self.run(args[1] if self.issue(args[0]) else args[2])
        elif op == ".loop":
            while self.issue(args[0]):
                self.run(args[1])
        elif op == "observe":
            self.observed[args[0]].append(self.clock)
            if self.stop_at_grid and args[0] == "pairedInterpolation":
                raise Cutoff
            self.run(args[1])
        elif op == "askTable":
            self.query(*(self.stacks[i] for i in args))
        elif op in ("addFlow", "mulFlow"):
            self.arithmetic(args[0], op == "mulFlow")
        elif op != ".nop":
            raise ValueError(f"outside the supported paths at {op}")

    def framed(self, body, *, start=".header"):
        arms = dict(re.findall(r"^  \| (\.\w+) => (\.take .*(?:\n    .*)*)",
                               source("Ports"), re.M))
        code = {key: parse_code(text, {"true": True, "false": False})
                for key, text in arms.items()}
        label = start
        try:
            while label:
                if label == ".body":
                    self.run(body)
                    label = ".trim"
                else:
                    label = self.issue(code[label])
        except Cutoff:
            return False
        return True

    def contents(self):
        return {k: v[::-1] for k, v in self.stacks.items() if v}


def encode(n, relation):
    return [True]*n + [False] + [(i, j) in relation for i in range(n) for j in range(n)]


def digits(count):
    return [c == "1" for c in bin(count)[:1:-1]]


def check_order(body, original, pred, core, count, fuel):
    """Check a halt or compare both programs at the first actual grid call."""
    n, h = len(pred), len(core)
    relation = {(i, j) for i in range(n) for j in range(n) if pred[j] >> i & 1}
    bits = encode(n, relation)
    m = Machine(bits, fuel, stop_at_grid=True)
    if h == 0 or h == n:
        assert m.framed(body)
        assert m.contents() == {".output": digits(count)}
        assert len(m.observed["ordered"]) == h**h
        assert len(m.observed["unitCoefficient"]) == (count if h else 1)
        return ("full" if h else "empty"), None
    other = Machine(bits, fuel, stop_at_grid=True)
    assert not m.framed(body) and not other.framed(original)
    assert m.observed["pairedInterpolation"] == [m.clock]
    assert other.observed["pairedInterpolation"] == [other.clock]
    assert m.clock == other.clock + 3*h + 5 and m.contents() == other.contents()
    assert m.contents()["slot.core"] == [True]*h
    assert m.contents()["loop.core"] == [b for i in sorted(core) for b in [True]*i+[False]]
    assert m.contents()[".size"] == [True]*n
    assert m.contents()[".source"] == bits[n+1:]
    pops = []
    value = 0
    for b in m.contents()["slot.counts"]:
        if b:
            value += 1
        else:
            pops.append(value)
            value = 0
    assert not value and sum(pops) == n and len(pops) == h + (h+1)**2
    return "proper", tuple(pops)


def continuations(tree, target, tail=(".nop",)):
    """Enumerate suffixes of a named call. A loop body returns to its test."""
    op, *args = tree
    if op == "observe":
        if args[0] == target:
            yield tail
        else:
            yield from continuations(args[1], target, tail)
    elif op == ".seq":
        yield from continuations(args[0], target, (".seq", args[1], tail))
        yield from continuations(args[1], target, tail)
    elif op == ".test":
        for arm in args[1:]:
            yield from continuations(arm, target, tail)
    elif op == ".loop":
        yield from continuations(args[1], target, (".seq", tree, tail))


def unary_labels(body, target):
    """Compile structural paths to explicit jumps. Only unary paths can be stepped."""
    code, sites = {}, []

    def wire(tree, path, ret):
        op, *args = tree
        if op == "observe":
            entry = wire(args[1], path, ret)
            if args[0] == target:
                sites.append((path, entry, ret))
            return entry
        if op == ".nop":
            return ret
        if op == ".seq":
            right = wire(args[1], path + (1,), ret)
            return wire(args[0], path + (0,), right)
        if op == ".loop":
            code[path] = args[0], wire(args[1], path + (1,), path), ret
        elif op == ".test":
            code[path] = (args[0], wire(args[1], path + (1,), ret),
                          wire(args[2], path + (2,), ret))
        elif op == ".step":
            code[path] = args[0], ret, ret
        # Other primitives have a label but no executable instruction here.
        return path

    wire(body, (), None)
    (base, entry, exit_pc), = sites
    return code, base, entry, exit_pc


def resume(code, pc, contents, steps):
    """Restore a fresh machine using only the saved label and nonempty stacks."""
    m = Machine([], steps)
    m.stacks.update({k: v[::-1] for k, v in contents.items()})
    for _ in range(steps):
        instruction, yes, no = code[pc]
        pc = yes if m.issue(instruction) else no
    return pc, m.contents()


class Probe(Machine):
    """Capture the pending instruction in the recursive interpreter at cutoff."""

    def issue(self, tree):
        if self.clock == self.fuel:
            self.pending = tree
        return super().issue(tree)


def check_return():
    """Exercise an actual exit from the same unary power builder on exponent 3."""
    power = program("pow2U", arguments=["E", "E'", "P", "D", "T"])
    wrapped = ".seq", power, program("put", arguments=["returned", True])
    code, _, pc, end = unary_labels(power, "pow2U")
    outer, base, label, after = unary_labels(wrapped, "pow2U")
    assert end is None and after in outer
    state = mounted = {"E": [True]*3}
    for tick in range(60):
        assert state == mounted
        assert label == (after if pc is None else base + pc)
        if tick == 59:
            break
        pc, state = resume(code, pc, state, 1)
        label, mounted = resume(outer, label, mounted, 1)
    assert pc is None and state == {"E": [True]*3, "P": [True]*8}
    label, mounted = resume(outer, label, mounted, 1)
    ref = Machine([], 60)
    ref.stacks["E"] = [True]*3
    ref.run(wrapped)
    assert ref.clock == 60 and label is None
    assert mounted == ref.contents() == {**state, "returned": [True]}


def check_prefix(body):
    bits = encode(3, {(0, 1)})
    # Build a top-first snapshot from the tuple and census, independently
    # of either controller. Each restore reverses the nonempty stacks.
    stacks = {".source": bits[4:], ".size": [True]*3,
              "loop.core": [False, True, False], "loop.word": [False, True, False],
              "loop.bound": [True], "slot.core": [True, True],
              "slot.counts": [True, False]*3 + [False]*8,
              ".work.wd": [True]*11, ".work.acc": [False]*11}
    # A label inside a controller is its call path followed by the local path.
    # Compare at entry, around the first pow2U test and inside its loops.
    call = program("pairedInterpolation")
    code, _, pc, _ = unary_labels(call, "pairedInterpolation")
    controllers = [(program("pairedBody"), 2154), (body, 2165)]
    sites = [unary_labels(tree, "pairedInterpolation") for tree, _ in controllers]
    saved = [(entry, stacks) for _, _, entry, _ in sites]
    state, previous = stacks, 0
    for tick in (0, 1, 2, 31, 111, 112, 113, 255, 1024, 8191, 47834, 47835):
        delta = tick - previous
        previous = tick
        pc, state = resume(code, pc, state, delta)
        ref = Probe(bits, tick)
        ref.stacks.update({k: v[::-1] for k, v in stacks.items()})
        try:
            ref.run(call)
        except Cutoff:
            assert ref.clock == tick and ref.contents() == state
            assert ref.pending is code[pc][0]
        else:
            raise AssertionError("unexpected standalone interpolation return")
        for i, (tree, start) in enumerate(controllers):
            outer, base, _, _ = sites[i]
            saved[i] = resume(outer, *saved[i], delta)
            assert saved[i] == (base + pc, state)
            m = Probe(bits, start + tick)
            assert not m.framed(tree) and m.contents() == state
            assert m.pending is outer[base + pc][0]
            assert m.observed["pairedInterpolation"] == [start]
            assert not m.observed["unitCoefficient"]
            assert m.observed["pow2U"] == ([start + 112] if tick >= 112 else [])
    for name, n in (("slot.core", 2), (".size", 3), ("grid.R", 11),
                    ("grid.Y", 6), (".work.wd", 11)):
        assert state[name] == [True]*n
    assert state[".work.acc"] == [False]*11
    assert state["slot.counts"] == [True, False]*3 + [False]*8
    assert state[".source"] == bits[4:]


def predictions():
    """Return independent expected (case, count, transitions, fuel) rows."""
    if not __debug__:
        raise RuntimeError("enable assertions for flow replay")
    from runpy import run_path
    costs = run_path(str(Path(__file__).with_name("check-time-bounds.py")))
    defs = costs["definitions"]()
    body = program("adaptiveBody")
    check_return()
    check_prefix(body)
    cases = [(f"antichain {n}", n, set(), factorial(n)) for n in range(6)]
    cases.extend([("edge", 2, {(0, 1)}, 1), ("reverse", 2, {(1, 0)}, 1),
                  ("matching", 4, {(0, 1), (2, 3)}, 6)])
    rows = []
    for name, n, relation, count in cases:
        budget = "fullBudget" if relation else "emptyBudget"
        fuel = costs["evaluate"](defs, budget, costs["polynomial"](n))[""]
        bits = encode(n, relation)
        m = Machine(bits, fuel)
        assert m.framed(body), (name, m.clock)
        assert m.contents() == {".output": digits(count)}
        assert len(m.observed["ordered"]) == (n**n if relation else 1)
        assert len(m.observed["unitCoefficient"]) == (count if relation else 1)
        assert not m.observed["pairedInterpolation"]
        short = Machine(bits, m.clock-1)
        assert not short.framed(body) and short.contents() == m.contents()
        # Start each doubling attempt with a fresh store and no expected clock.
        for level in range((m.clock-1).bit_length()+1):
            trial = Machine(bits, 2**level)
            if trial.framed(body):
                assert trial.clock == m.clock and trial.contents() == m.contents()
                assert level == (m.clock-1).bit_length()
                break
            assert trial.clock == 2**level < m.clock
        else:
            raise AssertionError(f"no successful doubling attempt for {name}")
        rows.append((name, count, m.clock, fuel))
    return rows


if __name__ == "__main__":
    for name, count, clock, fuel in predictions():
        print(f"Python model {name} returned {count} in {clock} of {fuel} transitions.")
    print("Matched 12 resumed prefixes through 50000, 49989 and 47835 standalone.")
    print("Checked the unary power return at 59 and continuation at 60. No Lean execution.")
