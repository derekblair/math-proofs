"""Probe the first Lagrange copy on the unshortened paired trace.

Use a calculated address. Issue the instructions in short windows.
Separately check each affine family of moves with the parsed code.
"""
from check_empty_clock import prices
from check_entry import entry_charges, sample
from check_flow import Machine
from check_interpolation import dimensions
from check_lagrange import cost, positive, reader
from check_width import primitive


class Marks:
    """Represent a stack known to contain only true bits."""

    def __init__(self, count):
        assert count >= 0
        self.count = count

    def __bool__(self):
        return self.count > 0

    def pop(self):
        assert self.count > 0
        self.count -= 1
        return True

    def append(self, bit):
        assert bit is True
        self.count += 1


def table(n, width, points):
    """Build each low word by convolution and compare to the two-cell solve."""
    tape = []
    ticks = 0
    for t in range(1, points+1):
        value = sum(t**i * (2*t+1)**(n-i) for i in range(n+1))
        measured, charge = sample(width, n, t)
        assert measured == value
        ticks += charge
        for x in (t, value):
            low = bin(x)[:1:-1]
            assert 0 < len(low) < width
            tape.extend((b == "1", 1) for b in low)
            tape.append((False, width-len(low)))
    assert sum(size for _, size in tape) == 2*width*points
    return tape, ticks


def window(width, start, length):
    """Begin at a live fork. The failed pop transfers control to moveAll."""
    assert 0 <= start <= width and start+length <= 2*width+1
    _, fork, restore = primitive("copyAll", "pw", "qw", "t1")
    assert fork[0] == restore[0] == ".loop" and fork[2] == restore[2] == (".nop",)
    machine = Machine([], length)
    machine.stacks.update(pw=Marks(width-start), qw=Marks(start), t1=Marks(start))
    label = fork
    for j in range(start, start+length+1):
        k = max(j-width-1, 0)
        actual = tuple(machine.stacks[key].count for key in ("pw", "qw", "t1"))
        assert actual == (max(width-j, 0)+k, min(j, width), min(j, width)-k)
        assert (label is fork) == (j <= width)
        if j < start+length and not machine.issue(label[1]):
            assert label is fork
            label = restore
    assert machine.clock == length
    return actual


class AffineMarks:
    """Lengths are affine in the loop index. Store the two endpoint values.

    Push and pop add constants. A branch must be uniform over the
    interval, so an empty/nonempty disagreement invalidates the check.
    """

    def __init__(self, lo, hi):
        assert min(lo, hi) >= 0
        self.lo, self.hi = lo, hi

    def __bool__(self):
        assert (self.lo == 0) == (self.hi == 0)
        return self.lo > 0

    def pop(self):
        assert self
        self.lo -= 1
        self.hi -= 1
        return True

    def append(self, bit):
        assert bit is True
        self.lo += 1
        self.hi += 1


def check_copy(width, tree):
    """Check all 2W+2 copy indices symbolically, including the failed pops."""
    assert width >= 0
    seq, fork, restore = tree
    assert seq == ".seq" and fork[0] == restore[0] == ".loop"
    assert fork[2] == restore[2] == (".nop",)
    twice = [0, 0, 0]

    def family(code, state, a, b, success):
        m = Machine([], 1)
        keys = ("pw", "qw", "t1")
        m.stacks = dict(zip(keys, map(AffineMarks, state(a), state(b)), strict=True))
        for i, stack in enumerate(m.stacks.values()):
            twice[i] += (b-a+1)*(stack.lo+stack.hi)
        assert m.issue(code) is success
        assert tuple(m.stacks[k].lo for k in keys) == state(a+int(success))
        assert tuple(m.stacks[k].hi for k in keys) == state(b+int(success))

    def spreading(i):
        return width-i, i, i

    def returning(i):
        return i, width, width-i

    assert spreading(width) == returning(0)
    for loop, state in [(fork, spreading), (restore, returning)]:
        if width:
            family(loop[1], state, 0, width-1, True)
        family(loop[1], state, width, width, False)

    # Independently issue the final moves, the empty test and drop.
    moves = min(8, width)
    m = Machine([], moves+2)
    m.stacks.update(pw=Marks(width-moves), qw=Marks(width), t1=Marks(moves))
    m.run(restore)
    assert m.clock == moves+1
    assert (m.stacks["pw"].count, m.stacks["qw"].count, m.stacks["t1"].count) == returning(width)
    m.run(primitive("drop", "qw"))
    assert m.clock == moves+2 and m.stacks["qw"].count == max(0, width-1)
    assert twice == [c*width*(width+1) for c in (2, 3, 2)]
    return tuple(x//2 for x in twice)


def predictions():
    if not __debug__:
        raise RuntimeError("enable assertions for packed replay")
    assert reader["body"]("Lagrange", "Lag.setup")[1].startswith(
        ".seq (copyAll (l .pw) (l .qw) (l .t1)) (.seq (drop (l .qw))")
    for n in range(6):
        points, _, width = dimensions(0, n)
        tape, solves = table(n, width, points)
        first, _, front = entry_charges(n)
        sweep = cost("sweepCharge", points, width, points, points*(points+1)//2)
        start = first + front + cost("Builder.finishCost", 66283, n) + sweep + solves
        outside = (4*n**5 + 5*n**4 + 67*n**3 + 84*n**2 + 274*n + 314)//2
        assert start + positive(points, width, n*n+2) + outside-first == prices(n)[0]
        areas = check_copy(width, primitive("copyAll", "pw", "qw", "t1"))
        window(width, 0, 8)
        window(width, width//2, 8)
        pw, qw, tmp = window(width, width-8, 17)
        yield (f"Packed n {n} records {points} blocks {len(tape)} start {start} "
               f"empty {start+width} restored {pw},{qw},{tmp} "
               f"areas {','.join(map(str, areas))}.")


if __name__ == "__main__":
    print(*predictions(), sep="\n")
