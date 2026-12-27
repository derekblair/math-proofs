"""Check the fixed collision template against tree compilation and signed pins.

Run with python3 -B and assertions enabled. The solver sees the arity, ordered
jobs and size of the vertex set. The tree compiler is a separate oracle.
"""
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import chain

from check_archive import c
from check_compact import more_cases
from check_direct import before
from check_discovery import checked_pairs
from check_joint import cases
from check_overlay import Overlay, check, emit, exhaustive, formulas
from check_pair import factor, stress
from check_segments import advance


@dataclass(frozen=True)
class Loop:
    body: tuple


@cache
def pattern(p):
    """Offsets are relative to scratch zero. Only role IDs occur in loads."""
    def leaf(s, role):
        yield 'const', s, 1
        yield 'load', s, role

    def weight(s, row):
        if isinstance(row, int):
            yield from leaf(s, row)
        else:
            left, right = row
            yield from weight(s, left)
            yield from weight(s+1, right)
            yield 'mul', s, None

    def inject(s, rows):
        if not rows:
            yield 'const', s, 1
            return
        first, *tail = rows
        yield 'const', s, 0
        yield Loop((*weight(s+1, first), ('add', s, None)))
        yield from inject(s+1, tail)
        yield 'mul', s, None
        yield 'const', s+1, 0
        for i in reversed(range(len(tail))):
            merged = tail[:i] + [(first, tail[i])] + tail[i+1:]
            yield from inject(s+2, merged)
            yield 'add', s+1, None
        yield 'const', s+2, -1
        yield 'mul', s+1, None
        yield 'add', s, None

    return (*leaf(0, 0), *leaf(1, 1), ('mul', 0, None),
            *inject(1, range(2, p+2)), ('mul', 0, None))


def dimensions(p):
    blocks = pattern(p)
    bodies = [b.body for b in blocks if isinstance(b, Loop)]
    loops = len(bodies)
    fixed = len(blocks)-loops
    repeated = sum(map(len, bodies))
    assert all(body and body[-1][0] == 'add' for body in bodies)
    assert all(not isinstance(op, Loop) for body in bodies for op in body)
    assert loops <= min(fixed, repeated)
    assert fixed+repeated+1 <= 2*(factor(p, 2)+7)
    return fixed, repeated, loops


def stream(blocks, job, counts):
    """Yield a symbolic instruction and its current image, counting each read."""
    x, y, images = job
    loops = visits = length = 0
    for block in blocks:
        if isinstance(block, Loop):
            loops += 1
            for a in images:
                visits += 1
                for op in block.body:
                    length += 1
                    yield op, a
        else:
            length += 1
            yield block, None
    counts.update(headers=loops, image_reads=visits, instructions=length,
                  jobs=1, transfers=1+loops+visits+length)


def bind(blocks, job, n, base, counts):
    x, y, _ = job
    for (op, s, arg), a in stream(blocks, job, counts):
        j = base+s
        if op == 'const':
            yield op, j, arg, None
        elif op == 'load':
            assert (arg < 2) == (a is None)
            vertex = x if arg == 0 else y if arg == 1 else a
            yield 'mul', j, j, arg*n+vertex
        else:
            assert op in ('add', 'mul') and arg is None
            yield op, j, j, j+1


class Template(Overlay):
    """Keep the fixed template and one reversed copy of each bucket."""
    def __init__(self, n, p, pairs, stats):
        self.n = n
        self.base = (p+2)*n
        self.cells = self.base+3*p+2
        self.blocks = pattern(p)
        self.jobs = [(x, y, tuple(reversed(images))) for x, y, images in pairs]
        fixed, repeated, loops = dimensions(p)
        template = fixed+repeated+loops
        images = sum(len(job[2]) for job in self.jobs)
        e = len(self.jobs)
        coeff = factor(p, 2)+7
        self.capacity = (n+1)*coeff
        self.width = c(self.capacity+1)
        self.bound = (images+e)*coeff

        # Tick once per instruction and once per stop without encoding addresses.
        counts = Counter()
        high, fee = 0, 1
        for job in reversed(self.jobs):
            top = 0
            for _ in stream(self.blocks, job, counts):
                top = advance(self.width, top)
                fee += self.width
            top = advance(self.width, top)
            assert top == fixed+repeated*len(job[2])+1 <= (len(job[2])+1)*coeff
            high = top if before(self.width, high, top) else high
            fee += self.width+2*(self.width+1)+1
        self.depth, self.length = high, counts['instructions']
        assert self.length == e*fixed+images*repeated
        assert self.depth <= min(self.capacity, self.length+e)
        assert self.length+e <= self.bound
        assert fee == 1+(self.length+e)*self.width+e*(2*(self.width+1)+1)
        assert counts['headers'] == e*loops and counts['image_reads'] == images*loops
        self.reads = counts['transfers']
        assert self.reads == e+self.length+(e+images)*loops <= e+2*self.length
        stats.update(hosts=1, empty=not e, pairs=e, instructions=self.length,
                     survey=fee, occupied=self.depth, reserved=self.capacity,
                     template=template, job_records=e+images, reversal=2*(e+images),
                     survey_reads=self.reads, survey_images=counts['image_reads'])

    def programs(self, stats):
        counts = Counter()
        for job in self.jobs:
            yield bind(self.blocks, job, self.n, self.base, counts)
        assert counts['transfers'] == self.reads and counts['instructions'] == self.length
        stats.update(emission_reads=counts['transfers'], emission_images=counts['image_reads'])


def compare_programs(plan, p, pairs):
    """Compare every register, literal, operand and instruction in order."""
    references = formulas(plan.n, p, pairs, tail_first=True)
    for program, tree in zip(plan.programs(Counter()), references, strict=True):
        for op, expected in zip(program, emit(tree, plan.base), strict=True):
            assert op == expected


def checked_plan(graph, p, stats):
    pairs = checked_pairs(graph, p, stats)
    plan = Template(len(graph), p, pairs, stats)
    compare_programs(plan, p, pairs)
    return plan


def shape_tests():
    # Test the compiler before filtering, including buckets shorter than p.
    stats = Counter()
    for p in range(7):
        pairs = [(2, 0, bucket) for bucket in ((), (3,), (3, 1), (4, 3, 1, 5))]
        plan = Template(6, p, pairs, stats)
        compare_programs(plan, p, pairs)
        print('arity, fixed, repeated, loops', p, *dimensions(p))
    print('compiler comparisons', stats)
    # A long bucket needs no recursion on host data during survey or emission.
    plan = Template(4098, 2, [(0, 1, range(2, 4098))], Counter())
    assert sum(1 for program in plan.programs(Counter()) for _ in program) == plan.length


def main():
    shape_tests()
    for name, inputs in [('previous', chain(cases(), more_cases())), ('stress', stress())]:
        stats = Counter()
        for case in inputs:
            check(*case, stats, None, checked_plan)
        assert stats['hosts'] == stats['discoveries'] == stats['initializations']
        assert stats['occupied'] == stats['initialized']
        assert stats['sweeps'] == stats['reciprocals'] == stats['openings']
        assert stats['entries'] == stats['output_words'] and stats['scalings'] == stats['queries']
        print(name, stats)
    exhaustive(checked_plan)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
