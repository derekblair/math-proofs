"""Check the proposed width packets on the parsed labels and unary heights.

Each band consumes a fixed number of equal bits. Each repeated row
translates all heights by a fixed vector. The first and last row must
take exactly the same branches, with one common translation. These
are grouped checks, disjoint in meaning from individual coverage.
"""
from functools import lru_cache

from check_flow import unary_labels
from check_paired_front import front
from check_step_witness import Witness
from check_steps import width_program
from check_width_route import KEYS, Uniform, add, difference, probes, route
from check_width_stream import decode


def packets(m, size=0):
    """A row contains (length, action) pairs. Isolate changes of support."""
    assert m >= 3 and size >= 0
    yield from width_plan(m, size)


def width_plan(m, size):
    """Also used over nonnegative polynomials with constant zero/nonzero tests."""
    empty = (1, 5)

    def copy(n):
        return [(n, 199), empty, (n, 39), empty]

    def product(n, width):
        row = [(1, 39), *copy(width)]
        yield 1, row
        yield n-2, row
        yield 1, [*row, empty, (n, 39), empty]

    x = m*(size+1)
    yield 1, [*(copy(size) if size else [empty, empty]), (1, 9)]
    yield from product(m, size+1)
    yield 1, copy(x)
    yield from product(x, x)
    yield from product(x*x, x)
    final = []
    for n in (x**3, 2*x**3, 4*x**3):
        final.extend(copy(n)*2 + [(n, 7), empty])
    for n in (x*x, x, x, size+1, m):
        final.extend([(n, 7), empty])
    yield 1, final


def read_row(code, pc, heights, bands):
    """A multi-step band must return to its own label on each iteration."""
    assert bands
    state = list(heights)
    path = []
    for n, expected in bands:
        assert n > 0 and pc in code
        tree, yes, no = code[pc]
        src, dst, extra = decode(tree)
        path.append(pc)
        if src != -1 and state[src] == 0:
            assert n == 1 and expected == 5
            pc = no
            continue
        word = 1
        if src != -1:
            assert state[src] >= n
            state[src] -= n
            word = 7
        for dest in (dst, extra):
            if dest != -1:
                assert dest != src
                state[dest] += n
                word = word*5+4
        assert word == expected and (n == 1 or (src != -1 and yes == pc))
        pc = yes
    return pc, tuple(state), path


def replay(path, submission):
    """Compare every boundary to the independent width route.

    At a repeated row a successful read requires height >= band length
    and a failed one requires height = 0. Both are affine constraints
    on the row index. No intermediate row or register is reset.
    """
    if not __debug__:
        raise RuntimeError("enable assertions")
    code, _, pc, stop = unary_labels(("observe", "width", width_program()), "width")
    heights = path.source(0)[1]
    pos = 0
    for count, bands in submission:
        assert count > 0 and pos < path.ticks
        tree, state, _ = path.source(pos)
        assert pc in code and code[pc][0] is tree and heights == state
        end_pc, first, labels = read_row(code, pc, heights, bands)
        stride = sum(n for n, _ in bands)
        if count > 1:
            assert pc == end_pc
            delta = difference(first, heights)
            last = add(heights, delta, count-1)
            assert min(last) >= 0
            last_pc, end, tail = read_row(code, pc, last, bands)
            assert last_pc == pc and labels == tail
            assert end == add(heights, delta, count)
            tree, state, _ = path.source(pos+(count-1)*stride)
            assert tree is code[pc][0] and last == state
        else:
            end = first
        heights, pc = end, end_pc
        pos += count*stride
    assert pc == stop and pos == path.ticks and heights == path.end[0]
    return pos, heights


def dense_check(cases=None):
    """Compare every action and every final register for small inputs."""
    total = 0
    if cases is None:
        cases = ((m, 0) for m in range(3, 13))
    for m, size in cases:
        plan = list(packets(m, size))
        ticks, heights = replay(route(m, size), plan)
        literal = Witness([])
        literal.stacks["size"] = [True]*size
        literal.stacks["base"] = [True]*m
        literal.run(width_program())
        assert tuple(len(literal.stacks[k]) for k in KEYS) == heights
        assert literal.codes == [z for count, bands in plan for _ in range(count)
                                 for n, z in bands for _ in range(n)]
        total += ticks
    return total


@lru_cache(maxsize=1)
def prediction():
    paths = []
    hist, _, _ = front(on_width=paths.append)
    path, = paths
    plan = list(packets(66283))
    ticks, state = replay(path, plan)
    end = sum(hist.values())
    assert state == (0,)*6+(8*66283**3, 0, 0, 0)
    return (f"WidthPackets start {end-ticks} packets {len(plan)} "
            f"bands {sum(len(b) for _, b in plan)} stop {end} width {state[6]}.")


def read_word(plan, j):
    """A random access check using only the repetition counts and bands."""
    if j < 0:
        return None
    for count, bands in plan:
        stride = sum(n for n, _ in bands)
        if j < count*stride:
            col = j % stride
            for length, word in bands:
                if col < length:
                    return word
                col -= length
            raise AssertionError("missing column")
        j -= count*stride
    return None


def observe(path, plan, ranks):
    """Run each requested instruction on the independently indexed stacks."""
    assert read_word(plan, path.ticks) is None
    machine = Witness([])
    for j in ranks:
        code, src, branch, dst = path.edge(j)
        machine.stacks = dict(zip(KEYS, map(Uniform, src), strict=True))
        assert machine.issue(code) is branch
        assert tuple(machine.stacks[k].count for k in KEYS) == dst
        assert read_word(plan, j) == machine.codes[-1]
    return ",".join(map(str, machine.codes))


@lru_cache(maxsize=1)
def index_predictions():
    if not __debug__:
        raise RuntimeError("enable assertions")
    rows = []
    m = 66283
    for n in range(6):
        path = route(m, n)
        plan = list(packets(m, n))
        ticks, _ = replay(path, plan)
        ranks = probes(m, n, ticks)
        bands = sum(len(bs) for _, bs in plan)
        words = observe(path, plan, ranks)
        rows.append(f"WidthSubmission n {n} packets {len(plan)} bands {bands} "
                    f"ticks {ticks} probes {len(ranks)} words {words}.")
    return tuple(rows)


@lru_cache(maxsize=1)
def view_prediction():
    from check_entry import entry_charges
    from check_width_stream import LONG_ROWS, extended_windows, schedule
    if not __debug__:
        raise RuntimeError("enable assertions")
    m = 66283
    path = route(m, 0)
    first, _, scale = entry_charges(0)
    base = first + scale
    _, windows, _ = schedule(path, LONG_ROWS)
    (_, a), (b, c), (d, _) = extended_windows(path, base, windows[0], LONG_ROWS)
    ranks = probes(m, 0, path.ticks)
    for left, right in [(a, b), (c, d)]:
        ranks.extend(j-base for j in [left-1, left, (left+right)//2, right-1, right])
    ranks = list(dict.fromkeys(ranks))
    words = observe(path, list(packets(m)), ranks)
    return f"WidthViews start {base} probes {len(ranks)} words {words}."


def strict_predictions():
    """Cut lengths and final words for strict rereads of the six width plans."""
    from check_entry import entry_charges
    if not __debug__:
        raise RuntimeError("enable assertions")
    for n in range(6):
        first, _, scale = entry_charges(n)
        base = first+scale
        path = route(66283, n)
        plan = list(packets(66283, n))
        ticks, _ = replay(path, plan)
        cuts = (1, 2*n+2, 2*n+3, ticks//2, ticks-1, ticks)
        words = observe(path, plan, [k-1 for k in cuts])
        yield (f"StrictWidth n {n} start {base} stop {base+ticks} "
               f"cuts {','.join(map(str, cuts))} words {words}.")


if __name__ == "__main__":
    print("Dense steps", dense_check())
    print("Nonempty dense steps", dense_check((m, n) for m in (3, 4) for n in range(1, 5)))
    print(prediction())
    print(*index_predictions(), sep="\n")
    print(view_prediction())
    print(*strict_predictions(), sep="\n")
