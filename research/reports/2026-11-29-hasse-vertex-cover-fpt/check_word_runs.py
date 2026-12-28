"""Count maximal runs of identical action words in chronological order.

Keep the two endpoint words at every join. Use the indexed path for
ordinary instructions and width loops. Count changes in a column pass
by comparing neighboring bit positions of its operand and accumulators.
"""
from dataclasses import dataclass
from functools import lru_cache
from itertools import groupby

from check_affine import checkpoints
from check_column_index import Columns
from check_paired_index import Index, Indexed, Width, paired_index
from check_steps import width_program
from check_width_route import KEYS


@dataclass(frozen=True)
class Runs:
    steps: int = 0
    count: int = 0
    first: int | None = None
    last: int | None = None

    def __add__(self, other):
        if not self.steps:
            return other
        if not other.steps:
            return self
        return Runs(self.steps+other.steps, self.count+other.count-(self.last == other.first),
                    self.first, other.last)

    def repeat(self, n):
        if not n or not self.steps:
            return Runs()
        return Runs(n*self.steps, n*self.count-(n-1)*(self.first == self.last),
                    self.first, self.last)


def literal(words):
    if not words:
        return Runs()
    return Runs(len(words), sum(1 for _ in groupby(words)), words[0], words[-1])


def width_runs(part):
    """Each loop repeats the successful test and body, then fails once."""
    def visit(tree, pos):
        op, *args = tree
        if op == ".nop":
            return Runs()
        if op == ".seq":
            left = visit(args[0], pos)
            return left + visit(args[1], pos+left.steps)
        first = literal([part.word(pos)])
        if op == ".step":
            return first
        assert op == ".loop"
        test, body = args
        n = part.path.edge(pos)[1][KEYS.index(test[1])]
        if not n:
            return first
        loop = (first + visit(body, pos+1)).repeat(n)
        return loop + literal([part.word(pos+loop.steps)])

    result = visit(width_program(), 0)
    assert result.steps == part.steps
    return result


def changes(w, y, old, new):
    """Within-scan changes, forward and back. Ignore the two empty reads.

    Forward words encode (y, old, new), rewind words encode (y, new).
    A reversal preserves the number of changes. An XOR with the next
    bit marks the adjacent differences, even for a signed extension.
    """
    def count(mask):
        if mask.bit_length() >= w:
            mask &= (1 << (w-1))-1
        return mask.bit_count()

    back = (y ^ (y >> 1)) | (new ^ (new >> 1))
    return count(back) + count(back | (old ^ (old >> 1)))


def split_changes(w, i, y, old, new):
    """The actual accumulators are old + y*2^i and new + y*2^(i+1).

    Split the scans at i. Use arithmetic shifts to carry the borrow
    when a low part is negative. Check the omitted adjacency separately.
    """
    assert 0 < i < w
    a, b, c = y >> i, (old >> i)+y, (new >> i)+2*y
    back = (((y >> (i-1)) ^ a) | ((new >> (i-1)) ^ c)) & 1
    forward = back | (((old >> (i-1)) ^ b) & 1)
    return changes(i, y, old, new) + changes(w-i, a, b, c) + forward + back


def product_changes(w, x, y):
    if x >= 0:
        left = x.bit_length()
        total = (w-left)*changes(w, y, 0, 0)
        old = 0
    else:
        # In the leading ones, after i rows the accumulator equals
        # (2^i-1)y. Leave enough space on both sides of the split so
        # extending either sign run cannot change an adjacency count.
        pad = y.bit_length()+2
        left = max(pad, (~x).bit_length())
        if w <= pad+left:
            left, total, old = w, 0, 0
        else:
            old = total = 0
            for _ in range(pad):
                new = 2*old+y
                total += changes(w, y, old, new)
                old = new
            assert old == (y << pad)-y
            each = split_changes(w, pad, y, -y, -y)
            assert each == split_changes(w, w-left-1, y, -y, -y)
            total += (w-left-pad)*each
            old = -y
            for i in range(w-left, w):
                new = 2*old+(y if (x >> (w-1-i)) & 1 else 0)
                total += split_changes(w, i, y, old, new)
                old = new
            return total
    for k in reversed(range(left)):
        new = 2*old+(y if (x >> k) & 1 else 0)
        total += changes(w, y, old, new)
        old = new
    return total


def division_changes(w, x, y):
    assert 0 <= x and 0 < y and max(x.bit_length(), y.bit_length()) <= w
    total = 2*(w-x.bit_length())*changes(w, y, 0, 0)
    old = 0
    for k in reversed(range(x.bit_length())):
        new = (2*old+((x >> k) & 1)) % y
        total += changes(w, y, old, old) + changes(w, y, old, new)
        old = new
    return total


def column_runs(part):
    # Every row starts a dispatch run, then a fresh run for each scan
    # and each failed read. The final failed dispatch (5) joins the
    # failed read at the end of the very last rewind (also 5).
    w, x, y = part.w, part.x, part.y
    assert w > 0
    count = (9*w+division_changes(w, x, y) if part.div
             else 5*w+product_changes(w, x, y))
    assert part.word(0) in (6, 7) and part.word(part.steps-2) == part.word(part.steps-1) == 5
    return Runs(part.steps, count, part.word(0), 5)


def summaries(trace, stops):
    """The requested checkpoints lie in or at the ends of literal stretches."""
    result = Runs()
    start = 0
    pending = iter(stops)
    stop = next(pending, None)
    for i in range(len(trace._ends)+1):
        last = i == len(trace._ends)
        end = len(trace._short) if last else trace._offsets[i]
        while stop is not None and stop <= result.steps+end-start:
            assert result.steps <= stop
            mid = start+stop-result.steps
            result += literal(trace._short[start:mid])
            yield result
            start, stop = mid, next(pending, None)
        result += literal(trace._short[start:end])
        if last:
            break
        start = end
        a, b = trace._first[i], trace._second[i]
        if a:
            words = [a, b] if b else [a]
            result += literal(words).repeat((trace._ends[i]-result.steps)//len(words))
        else:
            part = trace._local[i]
            result += width_runs(part) if isinstance(part, Width) else column_runs(part)
        assert result.steps == trace._ends[i]
    assert result.steps == trace.steps and stop is None


@lru_cache(maxsize=2)
def observations(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    trace = paired_index(full)
    stops = {i: tick for i, tick, _, _ in checkpoints()}
    if full:
        stops[49] = trace.steps
    return tuple(zip(stops, summaries(trace, stops.values()), strict=True))


def predictions(full):
    for terms, r in observations(full):
        yield (f"PairedRuns n 0 terms {terms} steps {r.steps} runs {r.count} "
               f"first {r.first} last {r.last}.")


def dense_check():
    """Compare with literal labels for columns, width loops and full small sweeps."""
    from check_affine import expand, run
    from check_paired_front import runs
    from check_paired_full import LiteralReconstruction, reconstruction
    from check_paired_samples import program, sweep
    from check_step_witness import Witness
    from check_width_route import index

    cases = steps = 0
    for w in (1, 2, 3, 4, 5, 17, 24):
        n = min(1 << (w-1), 5)
        for div in (False, True):
            for x in (range(2*n) if div else range(-n, n)):
                for y in (range(1, 2*n) if div else range(-n, n)):
                    words = expand(run(div, w, x, y, dense=True)[1])
                    assert column_runs(Columns(div, w, x, y)) == literal(words), (w, x, y, div)
                    cases += 1
                    steps += len(words)
    for size in range(4):
        for base in range(4):
            initial = (size, base) + (0,)*(len(KEYS)-2)
            part = Width(index(width_program(), (initial,)))
            m = Witness([])
            m.stacks.update(size=[True]*size, base=[True]*base)
            m.run(width_program())
            assert width_runs(part) == literal(m.codes)
            cases += 1
            steps += len(m.codes)
    for w, mask in [(4, "1"), (16, "1111"), (24, "110111"), (49, "11111111")]:
        m = LiteralReconstruction([])
        m.stacks.update(mask=[b == "1" for b in mask], grid=[True]*len(mask), pw=[True]*w)
        m.stacks[".work.wd"] = [True]*2
        trace = Index()
        packed = Indexed({k: runs(bits) for k, bits in m.contents().items()}, trace)
        m.run(program())
        sweep(packed)
        first = literal(m.codes)
        m.run(reconstruction())
        packed.run(reconstruction())
        packed.check()
        assert list(summaries(trace, [first.steps, m.clock])) == [first, literal(m.codes)]
        cases += 1
        steps += m.clock
    return cases, steps


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("Dense cases and steps", dense_check(), flush=True)
    for line in predictions(True):
        print(line, flush=True)
    assert observations(False) == observations(True)[:2]
