"""Record one base-five action word per observed instruction on antichains.

The parsed controller stops at its unique interpolation entry. Only the
coefficient word is supplied on return. Separate windows probe the inside
of that call. Record every pop (even a failed one) and every push in program
order, including actions that cancel.
"""
from math import factorial
import re

import check_flow as flow
from check_outside_clock import timing
from check_segments import controllers, entry_store, sparse, word
from check_drain import last_loop
from check_empty_clock import prices
from check_entry import entry_charges
from check_interpolation import dimensions
from check_lagrange import positive
from check_packed import AffineMarks, Marks
from check_width import primitive
from check_width_route import KEYS, route


def check_primitives():
    """Check the order in the routine bodies that check_flow models by hand."""
    for module, name, actions in (
        ("RowAddress", "beginRow", "-.factor"),
        ("RowAddress", "advance", "-.operand +.acc +.saved"),
        ("RowAddress", "resetWidth", "-.saved +.operand"),
        ("Seek", "seekCode", "-b.y -b.x +b.z -b.x +b.x"),
        ("Seek", "restoreCode", "-b.z +b.x +b.y"),
        ("MatrixAccess", "query", "-.acc"),
        ("WordRoutines", "transduce", "-.src +.dst"),
        ("WordRoutines", "zip", "-.x -.y +.z"),
        ("WordRoutines", "fork", "-.x +.y +.z"),
        ("Multiplier", "next", "-.factor"),
        ("Multiplier", "column", "-.operand -.acc +.saved +.result"),
        ("Multiplier", "restore", "-.saved -.result +.operand +.acc"),
    ):
        body, = re.findall(rf"^def {name}\b(.*(?:\n  .*)*)", flow.source(module), re.M)
        ops = re.findall(r"(\.take|\.put|emit) ([\w.]+)", body)
        assert [("-" if op == ".take" else "+") + k for op, k in ops] == actions.split(), name
    assert ".call (queryRoutine.onto (wireAt Rf Wd Ra Rs Tb)) .row fun d => put R d" in (
        flow.source("CoreOracle"))
    assert ".zero => (fork id (fun _ => false) ()).mount rhsZero.map" in flow.source("ALU")


class Witness(flow.Machine):
    def __init__(self, bits):
        super().__init__(bits, None, stop_at_grid=True)
        self.codes = []

    def tick(self):
        super().tick()
        self.codes.append(1)

    def take(self, stack):
        bit = stack.pop() if stack else None
        self.codes[-1] = 5*self.codes[-1] + (0 if bit is None else 1 + bit)
        return bit

    def put(self, stack, bit):
        assert isinstance(bit, bool)
        self.codes[-1] = 5*self.codes[-1] + 3 + bit
        stack.append(bit)

    def read(self, stack):
        """Begin an instruction. Further reads at this label use take."""
        self.tick()
        return self.take(stack)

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
                bit = self.take(stack)
                tree = args[1][bit]
            else:
                assert op == ".put"
                self.put(stack, bit if args[1] == "b" else args[1])
                tree = args[2]

    def query(self, row, width, addr, saved, table, result):
        assert not saved
        while self.read(row) is not None:
            while self.read(width) is not None:
                self.put(addr, True)
                self.put(saved, True)
            while self.read(saved) is not None:
                self.put(width, True)
        while self.read(addr) is not None:
            self.put(saved, self.take(table))
        # The failed address test, pop and replacement belong to one label.
        bit = self.take(table)
        self.put(table, bit)
        while (v := self.read(saved)) is not None:
            self.put(table, v)
            self.put(addr, True)
        while self.read(addr) is not None:
            pass
        self.tick()
        self.put(result, bit)

    def arithmetic(self, u, multiply):
        x, y, out, factor, saved, result, quo = [self.stacks[k] for k in u.values()]
        assert len(x) == len(y) and not any((out, factor, saved, result, quo))
        if not multiply:
            carry = 0
            while (a := self.read(x)) is not None:
                carry, digit = divmod(a + self.take(y) + carry, 2)
                self.put(saved, bool(digit))
            while (b := self.read(saved)) is not None:
                self.put(out, b)
            return
        while (b := self.read(x)) is not None:
            self.put(factor, b)
        while (b := self.read(y)) is not None:
            self.put(saved, b)
            self.put(out, False)
        while (b := self.read(saved)) is not None:
            self.put(y, b)
        while (e := self.read(factor)) is not None:
            prev = carry = 0
            # Mul.column and Mul.restore both read twice before either write.
            while (b := self.read(y)) is not None:
                d = self.take(out)
                carry, digit = divmod(prev + (e and b) + carry, 2)
                prev = d
                self.put(saved, b)
                self.put(result, bool(digit))
            while (b := self.read(saved)) is not None:
                d = self.take(result)
                self.put(y, b)
                self.put(out, d)
        while self.read(y) is not None:
            pass


def caller_codes(n):
    if not __debug__:
        raise RuntimeError("enable assertions for caller witnesses")
    check_primitives()
    body = controllers()[0]
    tail, = flow.continuations(body, "pairedInterpolation")
    bits = flow.encode(n, set())
    m = Witness(bits)
    assert not m.framed(body)
    first = m.clock
    assert m.observed["pairedInterpolation"] == [first]
    entry = {k: v for k, v in entry_store(bits, [], [], (n,), 0).items() if v}
    assert m.contents() == entry

    coefficient = sparse(0, (n,))
    assert coefficient == 1
    result = word(n*n+2, coefficient)
    m.stacks[".work.out"] = result[::-1]
    assert m.contents() == {**entry, ".work.out": result}
    assert m.framed(tail, start=".body")
    assert m.contents() == {".output": flow.digits(factorial(n))}
    expected = timing(n, set())
    assert expected.cuts == [(first, 0)] and m.clock-first == expected.last
    assert len(m.codes) == m.clock and m.codes[-1] == 5
    return m.codes[:first], m.codes[first:]


def predictions():
    for n in range(6):
        before, after = caller_codes(n)
        yield (f"Witness n {n} before {','.join(map(str, before))} "
               f"after {','.join(map(str, after))}.")


def windows(n):
    """Five absolute windows. Execute each instruction on parsed code."""
    before, after = caller_codes(n)
    first, _, front = entry_charges(n)
    g, _, width = dimensions(0, n)
    halt = prices(n)[0]
    copy = halt - len(after) - positive(g, width, n*n+2)
    assert first == len(before)
    grid = Witness([])
    code, _, pc, _ = flow.unary_labels(flow.program("pairedInterpolation"),
                                      "pairedInterpolation")
    for _ in range(15):
        op, yes, no = code[pc]
        pc = yes if grid.issue(op) else no
    yield first, grid.codes

    path = route(66283, n)
    m = Witness([])
    for j in range(path.ticks-9, path.ticks):
        op, src, branch, dst = path.edge(j)
        if not m.clock:
            m.stacks.update(zip(KEYS, map(Marks, src), strict=True))
        assert m.issue(op) is branch and tuple(m.stacks[k].count for k in KEYS) == dst
    assert m.stacks["pw"].count == width
    m.stacks.update(grid=[True]*g, mask=[True]*g)
    m.run(primitive("reader", "mask", "grid", "save", "source", "idx", "aux"))
    yield first+front+path.ticks-9, m.codes[:32]

    _, fork, restore = primitive("copyAll", "pw", "qw", "t1")
    m = Witness([])
    m.stacks.update(pw=Marks(8), qw=Marks(width-8), t1=Marks(width-8))
    m.run(fork)
    for _ in range(8):
        assert m.issue(restore[1])
    assert m.stacks["t1"].count == width-8
    yield copy+width-8, m.codes

    m = Witness([])
    m.stacks.update(pw=Marks(width-8), qw=Marks(width), t1=Marks(8))
    m.run(restore)
    m.run(primitive("drop", "qw"))
    _, loop, _ = primitive("zeroWord", "pw", "t2", "an")
    for _ in range(32):
        assert m.issue(loop[1])
        m.run(loop[2])
    assert m.stacks["an"] == [False]*32 and m.stacks["pw"].count == width-32
    yield copy+2*width+1-8, m.codes

    m = Witness([])
    m.stacks["lag.kn"] = [True]*g
    m.run(last_loop())
    assert m.clock == g+1 and not m.contents()
    yield halt-len(after)-m.clock, m.codes + after[:8]


def window_rows():
    for n in range(6):
        data = " ".join(f"{j}={','.join(map(str, zs))}" for j, zs in windows(n))
        yield f"ActionWindows n {n} {data}."


def copy_runs(width):
    """Read the actions on the entire affine family of successful tests.

    At each stack operation the endpoint heights must agree on emptiness.
    All updates are constant translations, so the intermediate branches
    and action digits are uniform throughout the interval.
    """
    assert width > 0
    _, fork, restore = primitive("copyAll", "pw", "qw", "t1")
    keys = ("pw", "qw", "t1")
    blocks = []
    for tree, state in ((fork, lambda i: (width-i, i, i)),
                        (restore, lambda i: (i, width, width-i))):
        assert tree[0] == ".loop" and tree[2] == (".nop",)
        for lo, hi, success in ((0, width-1, True), (width, width, False)):
            m = Witness([])
            m.stacks = dict(zip(keys, map(AffineMarks, state(lo), state(hi)), strict=True))
            assert m.issue(tree[1]) is success
            assert tuple(m.stacks[k].lo for k in keys) == state(lo+int(success))
            assert tuple(m.stacks[k].hi for k in keys) == state(hi+int(success))
            code, = m.codes
            blocks.append((hi-lo+1, code))
    return blocks


def copy_rows():
    for n in range(6):
        w = dimensions(0, n)[2]
        runs = copy_runs(w)
        data = " ".join(f"{length}*{code}" for length, code in runs)
        yield f"CopyActions n {n} {data}."


if __name__ == "__main__":
    print(*predictions(), sep="\n")
    print(*window_rows(), sep="\n")
    print(*copy_rows(), sep="\n")
