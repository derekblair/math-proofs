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
    offset: int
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
        yield Loop(s, tuple(weight(s+1, first)))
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
    fixed = len(blocks)  # Include each loop's initial zero.
    repeated = sum(len(body)+1 for body in bodies)  # Include its final add.
    assert all(not isinstance(op, Loop) for body in bodies for op in body)
    assert loops <= min(fixed, repeated)
    assert max(fixed+1, repeated) <= factor(p, 2)+7
    return fixed, repeated, loops


def reverse_push(images):
    src = []
    for a in reversed(images):
        src.append(a)
    return src


def read_images(n, src, counts):
    """Test the exclusive end before indexing, including the empty scan."""
    width = c(max(n, len(src))+1)
    end = len(src) & ((1 << width)-1)
    assert end == len(src) and n < 1 << width
    pos = fee = 0
    for _ in range(len(src)+1):
        ok = before(width, pos, end)
        fee += width+1  # Comparison and branch
        if not ok:
            assert pos == end and fee == len(src)*(4*width+1)+width+1
            counts.update(cursor=fee, end_tests=1)
            return
        assert pos < len(src)
        a = src[pos]
        assert 0 <= a < n
        nxt = advance(width, pos)
        assert nxt == pos+1 <= end
        fee += width+2*width  # Advance, address and data
        pos = nxt
        yield a
    raise AssertionError('cursor exhausted its fuel before the end test')


def stream(blocks, job, n, counts):
    """Yield a symbolic instruction and its current image, counting each read."""
    _, _, images = job
    loops = visits = length = 0
    for block in blocks:
        if isinstance(block, Loop):
            loops += 1
            length += 1
            yield ('const', block.offset, 0), None
            for a in read_images(n, images, counts):
                visits += 1
                for op in block.body:
                    length += 1
                    yield op, a
                length += 1
                yield ('add', block.offset, None), a
        else:
            length += 1
            yield block, None
    counts.update(headers=loops, image_reads=visits, instructions=length,
                  jobs=1, transfers=1+loops+visits+length)


def bind(blocks, job, n, base, counts):
    x, y, _ = job
    for (op, s, arg), a in stream(blocks, job, n, counts):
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
        self.jobs = [(x, y, reverse_push(images)) for x, y, images in pairs]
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
            for _ in stream(self.blocks, job, n, counts):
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
        # For discovered jobs each distinct bucket fits the host width.
        width = c(n+1)
        assert all(len(src) <= n for _, _, src in self.jobs)
        self.ends = counts['end_tests']
        self.cursor = counts['cursor']
        assert self.ends == loops*e
        assert self.cursor == loops*(images*(4*width+1)+e*(width+1))
        self.pass_limit = e+2*self.length+(4*width+1)*self.length
        assert self.reads+self.cursor <= self.pass_limit
        stats.update(hosts=1, empty=not e, pairs=e, instructions=self.length,
                     survey=fee, occupied=self.depth, reserved=self.capacity,
                     template=template, job_records=e+images, reversal=2*(e+images),
                     survey_cursor=self.cursor, survey_ends=self.ends, survey_limit=self.pass_limit,
                     survey_reads=self.reads, survey_images=counts['image_reads'])

    def programs(self, stats):
        counts = Counter()
        for job in self.jobs:
            yield bind(self.blocks, job, self.n, self.base, counts)
        assert counts['transfers'] == self.reads and counts['instructions'] == self.length
        assert counts['cursor'] == self.cursor and counts['end_tests'] == self.ends
        assert counts['transfers']+counts['cursor'] <= self.pass_limit
        stats.update(emission_reads=counts['transfers'], emission_images=counts['image_reads'],
                     emission_cursor=counts['cursor'], emission_ends=counts['end_tests'],
                     emission_limit=self.pass_limit)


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


def cursor_tests():
    """Cross powers of two independently in the host size and bucket length."""
    sizes = sorted({2**k+r for k in range(9) for r in (-1, 0, 1)})
    stats = Counter()
    for n in sizes:
        for d in (sizes if n else [0]):
            raw = [i % n for i in range(d)]
            seen = Counter()
            assert list(read_images(n, reverse_push(raw), seen)) == raw[::-1]
            width = max(n, d).bit_length()
            assert seen['cursor'] == d*(4*width+1)+width+1 and seen['end_tests'] == 1
            stats.update(seen)
            stats.update(images=d, empty=d == 0, longer=d > n)
    print('cursor boundaries', stats)

    # The compiler can scan repeated images even though discovery removes them.
    raw = [2, 3]*8
    job = (0, 1, reverse_push(raw))
    counts = Counter()
    tree, = formulas(4, 2, [(0, 1, raw)], tail_first=True)
    assert list(bind(pattern(2), job, 4, 16, counts)) == list(emit(tree, 16))
    assert counts['cursor'] == 3*(16*(4*5+1)+6) and counts['end_tests'] == 3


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
    cursor_tests()
    shape_tests()
    for name, inputs in [('previous', chain(cases(), more_cases())), ('stress', stress())]:
        stats = Counter()
        for case in inputs:
            local = Counter()
            check(*case, local, None, checked_plan)
            for key in ('reads', 'images', 'ends', 'cursor', 'limit'):
                assert local['emission_'+key] == local['sweeps']*local['survey_'+key]
            stats.update(local)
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
