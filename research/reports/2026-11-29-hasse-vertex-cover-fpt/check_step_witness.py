"""Record one base-five action word per caller instruction on antichains.

The parsed controller stops at its unique interpolation entry. Only the
coefficient word is supplied on return. No instruction inside that call is
represented here. Within an instruction, record every pop (even a failed
one) and every push in program order, including actions that cancel.
"""
from math import factorial
import re

import check_flow as flow
from check_outside_clock import timing
from check_segments import controllers, entry_store, sparse, word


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


if __name__ == "__main__":
    print(*predictions(), sep="\n")
