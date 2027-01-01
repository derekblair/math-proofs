"""Action words on the empty-input paired path up to the mask reader.

Issue each instruction through the scale builder. The unary width path
has a fixed sequence of actions across each checked family of iterations.
Return the live stacks and the original caller continuation together.
"""
from collections import Counter
from functools import lru_cache
from itertools import groupby
import re

from check_entry import programs, rename
import check_flow as flow
from check_grid_det import check_source as check_registers
from check_grid_minors import GridMinorMachine
from check_step_witness import Witness, check_primitives, controllers
from check_steps import width_program
from check_width_route import KEYS, Uniform, index


@lru_cache(None)
def read_program(registers):
    """Parse the read-only branch of recordOp, retaining every scratch write."""
    assert "((recordOp false).onto v.map) .next" in flow.source("TableFlow")
    env = dict(zip(".tab .idx .wid .cnt .buf .tmp .io".split(), registers, strict=True))
    text = flow.source("Records").split("def recordOp ", 1)[1].split("\n\n", 1)[0]
    text = text.replace("(if write then .swap else .copy)", ".copy")
    text = text.replace("(if write then .inr () else .inl .emit)", ".emit")
    text = re.sub(r"\(\.inl (\.\w+)\)", r"\1", text).replace("(.inr ())", "()")
    arms = re.findall(r"^  \| (\.\w+) => (.*(?:\n    .*)*)", text, re.M)
    return {key: flow.parse_code(body, env) for key, body in arms if key != ".swap"}


class GridWitness(Witness, GridMinorMachine):
    def run(self, tree):
        # All visited minors are 1 by 1, with no inversion to negate.
        assert tree[0] != "negFlow"
        if tree[0] != "readFlow":
            return super().run(tree)
        kind, reg = tree[1]
        assert kind == "tbl"
        registers = tuple(reg(k) for k in ".tab .idx .wid .cnt .buf .tmp .rhs".split())
        code = read_program(registers)
        assert not any(self.stacks[k] for k in registers[3:6])
        pc = ".next"
        while pc:
            nxt = self.issue(code[pc])
            if nxt is None:
                assert pc == ".emit"
            pc = nxt
        assert not any(self.stacks[k] for k in registers[3:6])


def width_words(start, observe=None, on_width=None):
    """Index checks every loop's translation and branch on the whole box.

    Sample the first instruction of each family on the resulting path.
    Its multiplicity is the product of the enclosing repetition counts.
    Empty tests are separate families, including on zero-trip loops.
    """
    tree = width_program()
    path = index(tree, (start,))
    if on_width is not None:
        on_width(path)
    hist = Counter()
    machine = Witness([])

    def issue(code, pos, copies, expected):
        actual, source, branch, dest = path.edge(pos)
        assert actual is code and branch is expected
        machine.stacks = dict(zip(KEYS, map(Uniform, source), strict=True))
        assert machine.issue(code) is branch
        assert tuple(machine.stacks[k].count for k in KEYS) == dest
        hist[machine.codes[-1]] += copies
        if observe is not None:
            observe(pos, machine.codes[-1], copies)

    def visit(node, pos, copies):
        op, *args = node
        if op == ".nop":
            return pos
        if op == ".seq":
            return visit(args[1], visit(args[0], pos, copies), copies)
        if op == ".step":
            issue(args[0], pos, copies, None)
            return pos+1
        assert op == ".loop"
        test, body = args
        n = path.edge(pos)[1][KEYS.index(test[1])]
        if n:
            issue(test, pos, copies*n, True)
            end = visit(body, pos+1, copies*n)
            pos += n*(end-pos)
        issue(test, pos, copies, False)
        return pos+1

    assert visit(tree, 0, 1) == sum(hist.values()) == path.ticks
    assert machine.clock == path.families
    return hist, path.end[0]


def runs(bits):
    return [(int(b), sum(1 for _ in group)) for b, group in groupby(bits)]


def front(observe=None, on_width=None):
    if not __debug__:
        raise RuntimeError("enable assertions for the paired path")
    check_primitives()
    check_registers()
    body = controllers()[0]
    tail, = flow.continuations(body, "pairedInterpolation")
    m = GridWitness(flow.encode(0, set()))
    assert not m.framed(body) and m.observed["pairedInterpolation"] == [m.clock]
    caller = m.contents()
    (sizes, tables), grid, clean, scale, *_ = programs()
    m.run(sizes)
    m.run(tables)
    rename(m, {"slot.grid": "G", "grid.Wd": "wid", "grid.Qc": "Mz"})
    m.run(grid)
    rename(m, {"G": "grid", "Mask": "mask", "wid": "z", "Mz": "a"})
    m.run(clean)
    m.run(scale)
    assert m.clock == len(m.codes)
    assert all(all(m.stacks[k]) for k in KEYS)
    width_observer = None
    if observe is not None:
        for pos, word in enumerate(m.codes):
            observe(pos, word, 1)
        width_observer = lambda j, z, n: observe(m.clock+j, z, n)
    start = tuple(len(m.stacks.pop(k)) for k in KEYS)
    hist, end = width_words(start, width_observer, on_width)
    hist.update(m.codes)
    state = {k: runs(v) for k, v in m.contents().items()}
    state.update({k: [(1, n)] for k, n in zip(KEYS, end, strict=True) if n})

    def finish(returned):
        # A residual wide word should fail before any attempt to unpack it.
        lengths = {k: sum(n for _, n in t) for k, t in returned.items() if t}
        assert lengths == {**{k: len(v) for k, v in caller.items()}, ".work.out": len(caller[".work.wd"])}
        resumed = Witness([])
        for k, t in returned.items():
            assert all(b in (0, 1) and n > 0 for b, n in t)
            resumed.stacks[k] = [bool(b) for b, n in reversed(t) for _ in range(n)]
        assert all(resumed.contents()[k] == v for k, v in caller.items())
        assert resumed.framed(tail, start=".body")
        assert resumed.contents() == {".output": [True]} and resumed.codes[-1] == 5
        return Counter(resumed.codes)

    return hist, state, finish


if __name__ == "__main__":
    for base in range(4):
        for size in range(4):
            literal = Witness([])
            literal.stacks.update(size=[True]*size, base=[True]*base)
            counts, result = width_words(tuple(len(literal.stacks[k]) for k in KEYS))
            literal.run(width_program())
            assert counts == Counter(literal.codes)
            assert result == tuple(len(literal.stacks[k]) for k in KEYS)
    counts, state, _ = front()
    print("Before mask reader", sum(counts.values()), state)
