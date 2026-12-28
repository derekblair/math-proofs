"""Follow the empty-input sample calls from the live mask through the last write.

Two.assemble and the caller both have a stack named z. Resolve twoWire
before execution so the sample number survives the nested solve. The only
specialization to the empty input is to reject unreachable branches.
"""
from collections import Counter
from functools import lru_cache
from itertools import groupby, product
import re

from check_affine import packed
import check_flow as flow
from check_lagrange import reader
from check_step_witness import Witness
from check_width import primitive


def unit(wires):
    names = "lhs rhs out factor saved result quo".split()
    return dict(zip(names, (wires[k] for k in "abcdefg"), strict=True))


@lru_cache(None)
def program():
    body = reader["body"]
    for module, name, expected in [
        ("PairedRun", "pairedSweep", "fromMask pairedSample"),
        ("PointDispatch", "dispatch", "Flow.test (emptyCode core) emptySolve (.seq packCensus p)"),
        ("EmptyKernel", "emptySolve", ".seq buildTwo <| .seq (divFlow alu) (moveWord c total tmp)"),
        ("EmptyKernel", "buildTwo", "Two.invoke Two.assemble (Sum.inl (Sum.inl ())) twoWire"),
        ("PointStack", "levels", ".loop tick step"),
        ("PointStack", "alu", "⟨a,b,c,d,e,f,g⟩"),
        ("SampleSweep", "alu", "⟨a,b,c,d,e,f,g⟩"),
    ]:
        assert " ".join(body(module, name)[1].split()) == expected, name
    assert body("PairedRun", "pairedSample")[1].startswith("dispatch (")
    assert "| .cnt => slot idx" in flow.source("SweepMount")

    mapping = flow.source("EmptyKernel").split("  map\n", 1)[1].split("  inv\n", 1)[0]
    wires = {}
    for line in mapping.splitlines():
        name, target = re.fullmatch(r"    \| \.(\w+) => \.(\w+(?: \d+)?)", line).groups()
        wires[name] = ".size" if target == "size" else target.replace(" ", ".")
    assert len(set(wires.values())) == len(wires) == 31
    wires["alu"] = unit(wires)
    tick = flow.parse_code(body("PointStack", "tick")[1], wires)
    wires["levels"] = (".loop", tick, ("unexpected positive level",))
    build = flow.program("assemble", constants=wires, extra={
        "EmptyOperands": "seed assemble strip", "PointStack": "prepare", "Pairs": "binInto addInto",
    })
    alu = unit({k: k for k in "abcdefg"})
    solve = (".seq", build, (".seq", ("divFlow", alu), primitive("moveWord", "c", "total", "tmp")))
    dispatch = (".test", primitive("emptyCode", "slot.core"), solve, ("unexpected nonempty core",))

    # Shadow the odometer's sweep only in this program.
    definitions = {name: (["p"], body(module, name)[1], False)
                   for module, names in (("SampleRound", ("fromMask", "evaluate")),
                                         ("SampleSweep", ("sweep", "emit"))) for name in names}
    return flow.program("fromMask", arguments=(dispatch,), local_defs=definitions,
                        constants={"idx": "cnt", "alu": alu})


def sweep(m):
    assert not m.s[".size"] and not m.s["slot.core"]
    caller = {k: list(v) for k, v in m.s.items() if v and k not in ("pw", "mask", "grid")}
    width = m.size("pw")
    mask = [b for b, n in reversed(m.s["mask"]) for _ in range(n)]
    assert width >= 2 and m.s["grid"] == ([(1, len(mask))] if mask else [])
    assert not caller.keys() & {"cnt", "den", "tab"}
    m.run(program())

    # Check the result only after returning. At zero labels the empty
    # assignment has coefficient one at every point of the grid.
    points = [i+1 for i, keep in enumerate(mask) if keep]
    table = []
    for t in points:
        for value in (t, 1):
            for b, n, _ in packed(value, width):
                if table and table[-1][0] == b:
                    n += table.pop()[1]
                table.append((b, n))
    expected = dict(caller, pw=[(1, width)], den=[(1, 1), (0, width-1)])
    if points:
        expected.update(cnt=[(1, len(points))], tab=table)
    assert {k: t for k, t in m.s.items() if t} == expected


class Literal(Witness):
    """Independent one-instruction reference on short tapes, including divPass."""

    def run(self, tree):
        if tree[0] != "divFlow":
            return super().run(tree)
        x, y, out, factor, saved, result, quo = (self.stacks[k] for k in tree[1].values())
        assert len(x) == len(y) and not any((out, factor, saved, result, quo))

        def move(src, dst):
            while (bit := self.read(src)) is not None:
                if dst is not None:
                    self.put(dst, bit)

        for src in (x, y):
            move(src, saved)
            assert saved[-1] is False
            move(saved, src)
        move(x, factor)
        while (b := self.read(y)) is not None:
            self.put(saved, b)
            self.put(out, False)
        move(saved, y)

        def restore():
            while (b := self.read(saved)) is not None:
                d = self.take(result)
                self.put(y, b)
                self.put(out, d)

        while (e := self.read(factor)) is not None:
            a, g = e, True
            while (b := self.read(y)) is not None:
                d = self.take(out)
                self.put(saved, b)
                self.put(result, d)
                a, g = d, g if a == b else a
            q = a or g
            self.put(quo, q)  # the same instruction as the failed y read
            restore()
            a, c = e, q
            while (b := self.read(y)) is not None:
                d = self.take(out)
                c, digit = divmod(a + (q and not b) + c, 2)
                self.put(saved, b)
                self.put(result, bool(digit))
                a = d
            restore()
        move(y, None)
        move(out, None)
        move(quo, saved)
        move(saved, out)


def check():
    from check_paired_tape import Tapes

    def runs(bits):
        return [(int(b), len(list(g))) for b, g in groupby(bits)]

    tests = steps = 0
    for n, width in ((0, 2), (1, 3), (2, 4), (3, 8), (4, 33)):
        for mask in product((False, True), repeat=n):
            literal = Literal([])
            literal.stacks.update(mask=list(mask), grid=[True]*n, pw=[True]*width)
            m = Tapes({k: runs(bits) for k, bits in literal.contents().items()})
            literal.run(program())
            sweep(m)
            assert m.hist == Counter(literal.codes)
            assert {k: t for k, t in m.s.items() if t} == {
                k: runs(bits) for k, bits in literal.contents().items()}
            tests += 1
            steps += literal.clock
    return tests, steps


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("Literal sample sweep comparisons and instructions", check())
