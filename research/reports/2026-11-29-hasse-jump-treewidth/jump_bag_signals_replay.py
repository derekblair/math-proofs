"""Replay bottom-up checks on arbitrary numerical bag tapes.

The reference reads backwards and traverses induced subgraphs of the
tree of row numbers. The stack scan never constructs that tree. Also
compare two acceptance tests on full reports with literal extensions.
"""

from collections import Counter
from itertools import permutations, product

from jump_automatic_replay import closure
from jump_decomposition_replay import cases, record
from jump_probe_cost_replay import probe
from jump_schedule_search_replay import attempt
from jump_solution_replay import inspect_list, reference, width


def scan(tape, x, transitions=None):
    """One vertex per pass. Return None on any structural failure."""
    stack = []
    for tip, bag in tape:
        here = x in bag
        if tip:
            stack.append((here, here, True))
            continue
        if len(stack) < 2:
            return None
        right, left = stack.pop(), stack.pop()
        if transitions is not None:
            transitions.add((here, left, right))
        lh, ls, lc = left
        rh, rs, rc = right
        if here:
            joins = (not ls or lh) and (not rs or rh)
        else:
            joins = not (ls and rs)
        stack.append((here, here or ls or rs, lc and rc and joins))
    return stack[0] if len(stack) == 1 else None


def check(n, edges, tape):
    """Return the only acceptable width, or None."""
    if scan(tape, 0) is None:  # Shape must still be checked when n is zero.
        return None
    for _, bag in tape:
        if any(x >= n for x in bag):
            return None
        if any(bag[i] == bag[j] for j in range(len(bag)) for i in range(j)):
            return None
    for x in range(n):
        _, seen, consistent = scan(tape, x)
        if not (seen and consistent):
            return None
    for x, y in edges:
        if not any(x in bag and y in bag for _, bag in tape):
            return None
    return width(tape)


def shape_cases():
    """Every tag string through length 13 with no vertices."""
    shapes = []
    for length in range(14):
        for tags in product((False, True), repeat=length):
            tape = tuple((tip, ()) for tip in tags)
            expected = reference(0, (), tape)
            assert check(0, (), tape) == (0 if expected == 0 else None), tape
            if expected == 0:
                shapes.append(tags)
    assert len(shapes) == 197
    print("empty order", 2**14 - 1, "tag strings,", len(shapes), "valid")
    return shapes


def signal_cases(shapes):
    """Every placement of a single vertex in every shape through 11 nodes."""
    stats, transitions, states = Counter(), set(), set()
    for tags in shapes:
        if len(tags) > 11:
            continue
        for rows in product(((), (0,)), repeat=len(tags)):
            tape = tuple(zip(tags, rows))
            expected = reference(1, (), tape)
            assert expected in ("missing", "gap", 0)
            result = scan(tape, 0, transitions)
            assert result == (bool(rows[-1]), expected != "missing", expected != "gap"), tape
            states.add(result)
            stats["connected" if expected == 0 else expected] += 1
    assert len(states) == 5
    assert transitions == set(product((False, True), states, states))
    print("placements", dict(stats), "fork inputs", len(transitions))


def row_cases():
    """All one- and three-node trees, all short rows including bad indices."""
    stats = Counter()
    for n, edges in cases():
        if n > 3:
            break
        if n < 2:
            continue
        rows = [row for i in range(3) for row in product(range(n + 1), repeat=i)]
        for tags in [(True,), (True, True, False)]:
            for bags in product(rows, repeat=len(tags)):
                tape = tuple(zip(tags, bags))
                expected = reference(n, edges, tape)
                good = isinstance(expected, int)
                assert check(n, edges, tape) == (expected if good else None), (n, edges, tape)
                stats["accepted" if good else expected] += 1
    assert set(stats) == {"index", "duplicate", "missing", "gap", "edge", "accepted"}
    print("rows", dict(stats))


def messages(n, edges, tapes, words):
    """Compare against a recursive probe and a map of all linear extensions."""
    order = closure(n, edges)
    rows = [[(x, y) in order for y in range(n)] for x in range(n)]
    graph = set(edges) | {(y, x) for x, y in edges}
    guess = next(i for i in range(n+1) if probe(n, graph, i)[0])
    first = next(i for i in range(n+1) if attempt(n, graph, i)[0])
    valid = {}
    for word in permutations(range(n)):
        pos = {x: i for i, x in enumerate(word)}
        if all(pos[x] < pos[y] for x, y in edges):
            valid[word] = max(n-1, 0) - sum(pos[x]+1 == pos[y] for x, y in edges)
    # Stand in for the producer's value. The list itself may be different.
    optimum = min(valid.values())
    stats = Counter()
    for tape in [record(n, graph, guess+1), *tapes]:
        measured = check(n, edges, tape)
        expected = reference(n, edges, tape)
        for t, b in product(range(first+2), range(n+2)):
            report = measured == b and t == guess and t <= b <= 5*(t+1) and len(tape) <= 2*n+1
            right = expected == b and t == first and t <= b <= 5*(t+1) and len(tape) <= 2*n+1
            for word, j in product(words, range(n+1)):
                feasible = report and inspect_list(rows, j, word)
                optimal = feasible and j == optimum
                assert feasible == (right and valid.get(word) == j)
                assert optimal == (right and valid.get(word) == j == optimum)
                stats["optimal" if optimal else "suboptimal" if feasible else "rejected"] += 1
    print("reports", n, "vertices, first guess", first, dict(stats))
    return stats


def report_cases():
    assert messages(0, (), [[], [(True, ()), (True, ()), (False, ())]], [(), (0,)])["optimal"] == 1
    # The alternate decomposition puts 0 and 2 together only at the root.
    # Its corruptions omit the edge or introduce a gap below the root.
    alt = [(True, (0, 1)), (True, (2,)), (False, (2, 0))]
    gap = [(True, (0, 1)), (True, ()), (False, ()), *alt[1:]]
    long = [(True, (0, 1, 2))] + [(True, ()), (False, ())] * 4
    assert reference(3, ((0, 2),), long) == 2 and len(long) > 7
    words = [*permutations(range(3)), (0, 2), (0, 0, 2), (0, 3, 2)]
    stats = messages(3, ((0, 2),), [alt, alt[:2] + [(False, ())], gap, long], words)
    assert stats["optimal"] == 4 and stats["suboptimal"] == 2
    # The full bag is valid for a chain but exceeds the report limit at t=0.
    chain = tuple((i, i+1) for i in range(6))
    words = [tuple(range(7)), tuple(reversed(range(7)))]
    full = [(True, tuple(range(7)))]
    assert check(7, chain, full) == 6
    assert messages(7, chain, [full], words)["optimal"] == 1
    # A nonzero guess, a wider valid decomposition than the first guess,
    # and an invalid claim that the successful guess was zero.
    edges = tuple(product(range(3), range(3, 7)))
    assert messages(7, edges, [], words)["optimal"] == 1


if __name__ == "__main__":
    signal_cases(shape_cases())
    row_cases()
    report_cases()
