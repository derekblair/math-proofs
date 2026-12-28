"""Check the complete finishWidth step index on the parsed unary Code.

A box contains the corners of the surrounding loop indices. Each
instruction must take the same branch there. The loop proof uses a
constant translation per pass, checked at every corner of the enlarged
box. No width cost, stack effect or loop-body price is supplied.
"""
from dataclasses import dataclass
from typing import Callable

from check_entry import entry_charges
from check_flow import Machine
from check_lagrange import cost
from check_packed import Marks as Uniform
from check_width import primitive
from check_steps import width_program

KEYS = ("size", "base", "a", "b", "c", "d", "pw", "save", "tmp", "aux")


def add(s, delta, n):
    return tuple(x + n*d for x, d in zip(s, delta, strict=True))


def difference(t, s):
    return tuple(y - x for x, y in zip(s, t, strict=True))


class Marks:
    """Uniform true bits. Each entry is the height at one corner."""

    def __init__(self, corners):
        assert min(corners) >= 0
        self.values = list(corners)

    def __bool__(self):
        assert min(self.values) > 0 or max(self.values) == 0, "nonuniform branch"
        return self.values[0] > 0

    def pop(self):
        assert self
        self.values = [x-1 for x in self.values]
        return True

    def append(self, bit):
        assert bit is True
        self.values = [x+1 for x in self.values]


@dataclass
class Path:
    end: tuple
    ticks: int
    families: int
    source: Callable

    def edge(self, j):
        if not 0 <= j < self.ticks:
            raise IndexError(j)
        code, state, branch = self.source(j)
        step = instruction(code, (state,), branch)
        dest = self.source(j+1)[1] if j+1 < self.ticks else self.end[0]
        assert step.end == (dest,)
        return code, state, branch, dest


def instruction(code, starts, expected):
    machine = Machine([], 1)
    machine.stacks = dict(zip(KEYS, map(Marks, zip(*starts, strict=True)), strict=True))
    assert machine.issue(code) is expected
    ends = tuple(zip(*(machine.stacks[k].values for k in KEYS), strict=True))
    return Path(ends, 1, 1, lambda _: (code, starts[0], expected))


def join(a, b):
    def source(j):
        return a.source(j) if j < a.ticks else b.source(j-a.ticks)
    return Path(b.end, a.ticks+b.ticks, a.families+b.families, source)


def index(tree, starts):
    op, *args = tree
    if op == ".nop":
        return Path(starts, 0, 0, lambda _: None)
    if op == ".step":
        assert args[0][0] == ".put" and args[0][-1] == (".jump", None)
        return instruction(args[0], starts, None)
    if op == ".seq":
        a = index(args[0], starts)
        return join(a, index(args[1], a.end))
    assert op == ".loop"
    test, body = args
    assert test[0] == ".take"
    counter = KEYS.index(test[1])
    n, = {s[counter] for s in starts}
    if n == 0:
        return instruction(test, starts, False)

    def row(box):
        first = instruction(test, box, True)
        return join(first, index(body, first.end))

    delta = difference(row(starts).end[0], starts[0])
    assert delta[counter] == -1
    # Check the inferred effect on the entire product of the old
    # box and [0,n-1]. Each inner loop checks its own count is fixed.
    corners = starts + tuple(add(s, delta, n-1) for s in starts)
    each = row(corners)
    assert each.end == tuple(add(s, delta, 1) for s in corners)
    final = tuple(add(s, delta, n) for s in starts)
    exit_step = instruction(test, final, False)

    def source(j):
        i, k = divmod(j, each.ticks)
        code, state, branch = each.source(k)
        return code, add(state, delta, i), branch

    return join(Path(final, n*each.ticks, each.families, source), exit_step)


def route(m, n):
    start = (n, m) + (0,)*(len(KEYS)-2)
    result = index(width_program(), (start,))
    assert result.ticks == cost("Builder.finishCost", m, n)
    end = dict.fromkeys(KEYS, 0)
    end.update(size=n, pw=8*(m*(n+1))**3)
    assert result.end == (tuple(end.values()),)
    return result


def dense(m, n):
    """Check every rank, including the identity of the instruction tree."""
    path = route(m, n)

    class Dense(Machine):
        def state(self):
            return tuple(len(self.stacks[k]) for k in KEYS)

        def issue(self, tree):
            code, state, branch, dest = path.edge(self.clock)
            assert code is tree and state == self.state()
            actual = super().issue(tree)
            assert actual is branch and dest == self.state()
            return actual

    literal = Dense([], path.ticks)
    literal.stacks.update(size=[True]*n, base=[True]*m)
    literal.run(width_program())
    assert literal.clock == path.ticks and literal.state() == path.end[0]
    assert all(all(s) for s in literal.stacks.values())
    return path.ticks


def probes(m, n, t):
    # Straddle the first, central and final rows of each product.
    x = m*(n+1)
    ranks = [0, 2*n+2, t//2, t-2, t-1]
    start = 2*n+3
    for level, (a, b) in enumerate([(m, n+1), (x, x), (x*x, x)]):
        size = 2*b+3
        for i in [0, a//2, a-1]:
            ranks.extend(start+i*size+k for k in [0, 1, b, b+1, b+2, size-1])
        ranks.extend([start+a*size, start+a*size+1, start+a*size+a+1])
        start += a*size+a+2
        if level == 0:
            start += 2*x+2
    return list(dict.fromkeys(ranks))


def post_width(n, path):
    """Resume at the mask reader. The first zero digit consumes a width mark."""
    machine = Machine([], 100_000)
    g = n+49
    w = path.end[0][KEYS.index("pw")]
    machine.stacks.update(grid=[True]*g, mask=[True]*g, pw=Uniform(w))
    machine.run(primitive("reader", "mask", "grid", "save", "source", "idx", "aux"))
    machine.run(primitive("transferAll", "source", "samples", "tmp"))
    assert machine.issue(primitive("peekCode", "samples"))
    machine.run(primitive("moveRun", "samples", "point"))
    pending = [b for t in range(1, g) for b in [False]+[True]*t]
    assert machine.stacks["samples"] == pending
    assert machine.stacks["idx"] == machine.stacks["point"] == [True]*g
    assert not any(machine.stacks[k] for k in ["mask", "grid", "save", "aux", "tmp", "source"])
    zero = primitive("zeroWord", "pw", "base", "z")
    assert zero[0] == ".seq" and zero[1][0] == ".loop"
    assert machine.issue(zero[1][1])
    machine.run(zero[1][2])
    assert machine.stacks["base"] == [True] and machine.stacks["z"] == [False]
    assert machine.stacks["pw"].count == w-1
    return machine.clock


def predictions():
    if not __debug__:
        raise RuntimeError("enable assertions for the width index")
    for n in range(6):
        m = 66283
        path = route(m, n)
        first, _, scale = entry_charges(n)
        ranks = probes(m, n, path.ticks)
        totals = [0]*len(KEYS)
        for j in ranks:
            _, src, _, dest = path.edge(j)
            totals = [a+b+2*c for a, b, c in zip(totals, src, dest, strict=True)]
        assert len(ranks) == len(set(ranks)) == (65 if n == 0 else 68)
        yield (f"WidthRoute n {n} start {first+scale} ticks {path.ticks} "
               f"end {first+scale+path.ticks} reader {post_width(n, path)} probes {len(ranks)} "
               f"heights {','.join(map(str, totals))}.")


if __name__ == "__main__":
    print(*predictions(), sep="\n")
