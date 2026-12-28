"""Probe the first Lagrange copy on the unshortened paired trace.

Use a calculated address. Only the instructions in the windows are
issued. Each includes all of its pushes and pops, with no collapsed loop.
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


def predictions():
    if not __debug__:
        raise RuntimeError("enable assertions for packed replay")
    assert reader["body"]("Lagrange", "Lag.setup")[1].startswith(
        ".seq (copyAll (l .pw) (l .qw) (l .t1))")
    for n in range(6):
        points, _, width = dimensions(0, n)
        tape, solves = table(n, width, points)
        first, _, front = entry_charges(n)
        sweep = cost("sweepCharge", points, width, points, points*(points+1)//2)
        start = first + front + cost("Builder.finishCost", 66283, n) + sweep + solves
        outside = (4*n**5 + 5*n**4 + 67*n**3 + 84*n**2 + 274*n + 314)//2
        assert start + positive(points, width, n*n+2) + outside-first == prices(n)[0]
        window(width, 0, 8)
        window(width, width//2, 8)
        pw, qw, tmp = window(width, width-8, 17)
        yield (f"Packed n {n} records {points} blocks {len(tape)} start {start} "
               f"empty {start+width} restored {pw},{qw},{tmp}.")


if __name__ == "__main__":
    print(*predictions(), sep="\n")
