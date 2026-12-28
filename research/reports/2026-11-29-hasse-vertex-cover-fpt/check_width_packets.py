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
from check_width_route import KEYS, add, difference, route
from check_width_stream import decode


def packets(m):
    """A row contains (length, action) pairs. Isolate changes of support."""
    assert m >= 3
    empty = (1, 5)

    def copy(n):
        return [(n, 199), empty, (n, 39), empty]

    def product(n, width):
        row = [(1, 39), *copy(width)]
        yield 1, row
        yield n-2, row
        yield 1, [*row, empty, (n, 39), empty]

    yield 1, [empty, empty, (1, 9)]
    yield from product(m, 1)
    yield 1, copy(m)
    yield from product(m, m)
    yield from product(m*m, m)
    final = []
    for n in (m**3, 2*m**3, 4*m**3):
        final.extend(copy(n)*2 + [(n, 7), empty])
    for n in (m*m, m, m, 1, m):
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


def dense_check():
    """Compare every action and every final register for small inputs."""
    total = 0
    for m in range(3, 13):
        plan = list(packets(m))
        ticks, heights = replay(route(m, 0), plan)
        literal = Witness([])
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


if __name__ == "__main__":
    print("Dense steps", dense_check())
    print(prediction())
