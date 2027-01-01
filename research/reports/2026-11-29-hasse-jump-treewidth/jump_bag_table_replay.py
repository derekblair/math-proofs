"""Compare the ternary table with elimination on the actual Hasse graphs.

Keep just the first passing tape per key. The small literal comparison
also checks that skipping impossible pairs does not change tie breaking.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_bag_signals_replay import check, scan
from jump_decomposition_replay import cases, exact_width, record
from jump_probe_cost_replay import probe
from jump_solution_replay import reference, report_bit, width


def accepts(n, edges, k, key, tape):
    interior, root = key
    if not len(tape) == 2*len(interior)+1 <= 2*n+1:
        return False
    if tape[-1][1] != root or width(tape) > k or scan(tape, 0) is None:
        return False
    region = set(interior + root)
    for _, row in tape:
        if len(set(row)) != len(row) or any(x not in range(n) or x not in region for x in row):
            return False
    for x in region:
        _, seen, connected = scan(tape, x)
        if not seen or not connected:
            return False
    return all(any(x in row and y in row for _, row in tape)
               for x, y in edges if x in region and y in region)


@cache
def keys(n):
    # First vertex varies slowest, with interior before root before omitted.
    return tuple(tuple(tuple(x for x in range(n) if marks[x] == side)
                       for side in (0, 1)) for marks in product(range(3), repeat=n))


@cache
def pairs(n, key):
    """Prune by record count, union and occurrence across the two children."""
    interior, root = map(set, key)
    region = interior | root
    # A child interior is absent from that child's root, so it cannot
    # occur at the parent. Both child regions must lie in the parent.
    children = [(q, set(q[0] + q[1])) for q in keys(n)
                if set(q[0]) <= interior and set(q[1]) <= region]
    return tuple((a, b) for a, left in children for b, right in children
                 if len(a[0])+len(b[0])+1 == len(interior)
                 and left | right | root == region and left & right <= root)


def candidates(n, key, table, literal):
    yield ((True, key[1]),)
    choices = product(table, repeat=2) if literal else pairs(n, key)
    for a, b in choices:
        if a in table and b in table:
            yield table[a] + table[b] + ((False, key[1]),)


def advance(n, edges, k, table, literal=False):
    out = {}
    for key in keys(n):
        if not literal and len(key[1]) > k+1:
            continue
        for tape in candidates(n, key, table, literal):
            if accepts(n, edges, k, key, tape):
                out[key] = tape
                break
    return out


def local_width(edges, key):
    """A prescribed root suggests an independent test with that bag filled."""
    interior, root = key
    names = {v: i for i, v in enumerate(interior + root)}
    graph = {(names[x], names[y]) for x, y in (*edges, *combinations(root, 2))
             if x in names and y in names}
    return exact_width(len(names), graph | {(y, x) for x, y in graph})


def enough(n, guess, degree=1):
    index = 5*(guess+1)+2
    budget = ((index+4)**(2*index+4))**degree
    quotient = budget
    for _ in range(n):
        quotient //= 3
    assert (quotient >= 1) == (3**n <= budget)
    return quotient >= 1


def automatic(n, edges):
    graph = set(edges) | {(y, x) for x, y in edges}
    guess = next(t for t in range(n+1) if probe(n, graph, t)[0])
    tape = record(n, graph, guess+1)
    assert report_bit(n, edges, guess, width(tape), tape)
    return guess, tape


def compare(n, edges, stats):
    assert len(set(keys(n))) == 3**n
    graph = set(edges) | {(y, x) for x, y in edges}
    optimum = exact_width(n, graph)
    expected = {key: local_width(edges, key) for key in keys(n)}
    guess, original = automatic(n, edges)
    assert enough(n, guess)
    assert guess <= optimum <= width(original) <= 5*(guess+1)
    stats["improved"] += optimum < width(original)
    passing = []
    for k in range(n+1):
        table = {}
        for _ in range(n+1):
            updated = advance(n, edges, k, table)
            if n <= 3:
                assert updated == advance(n, edges, k, table, literal=True)
                stats["literal rounds"] += 1
            table = updated
            stats["rounds"] += 1
        assert set(table) == {key for key, w in expected.items() if w <= k}
        stats["final keys tested"] += len(expected)
        first = next((w for w in table.values() if len(w) == 2*n+1
                      and check(n, edges, w) is not None and width(w) <= k), None)
        if first is not None:
            assert reference(n, edges, first) == width(first) <= k
            if not passing:
                assert width(first) == optimum
                assert report_bit(n, edges, guess, optimum, first)
                # Check the full interval of measured widths separately.
                # Enlarging a tape is independent of the table's choice
                # at larger allowances and need not keep an empty root.
                enlarged = first
                for target in range(optimum, max(1, n)):
                    if target > optimum:
                        peak = max((row for _, row in enlarged), key=len)
                        x = next(i for i in range(n) if i not in peak)
                        enlarged = tuple((tag, row if x in row else (x,) + row)
                                         for tag, row in enlarged)
                    assert check(n, edges, enlarged) == reference(n, edges, enlarged) == target
                    stats["measured widths"] += 1
            passing.append(k)
        stats["allowances"] += 1
    assert passing == list(range(optimum, n+1))
    stats["passing"] += len(passing)
    stats[f"optimum {optimum}"] += 1
    stats["orders"] += 1


def cutoff_controls():
    assert enough(39, 0) and not enough(40, 0)
    # At the first rejected order size for guess zero, keep the
    # original tape. Only the unused exact call gets the empty order.
    for edges in ((), tuple((i, i+1) for i in range(39))):
        guess, tape = automatic(40, edges)
        assert guess == 0 and not enough(40, guess)
        assert reference(40, edges, tape) == width(tape)
    count = 0
    for guess in range(12):
        for n in range(1201):
            enabled = enough(n, guess)
            w = 5*(guess+1)
            assert enabled or 3**n > (w+2)**(2*(w+1))
            count += 1
    print("cutoff comparisons", count, "fallback orders", 2)


def power_controls():
    # Each triple satisfies the proved inequalities on the guess and width.
    # Exercise both sides of each transition without building the ternary table.
    count = gains = 0
    for guess in range(12):
        index = 5*(guess+1)+2
        base = (index+4)**(2*index+4)
        for w in range(guess, 5*(guess+1)+1):
            floor_guess = max(w-1, 0)//5
            assert floor_guess <= guess
            assert floor_guess == min(t for t in range(guess+1) if w <= 5*(t+1))
            i = 5*(floor_guess+1)+2
            lower = (i+4)**(2*i+4)
            assert (w+2)**(w+1) <= lower <= base <= (w+2)**(73*(w+1))
            for d in (0, 1, 2, 4):
                n, power = 0, 1
                budget = base**d
                while 3*power <= budget:
                    n += 1
                    power *= 3
                assert enough(n, guess, d) and not enough(n+1, guess, d)
                assert enough(n, guess, d+1)
                assert power <= (w+2)**(73*d*(w+1))
                assert 3*power > lower**d
                gains += d > 1 and not enough(n, guess)
                count += 1
    assert enough(78, 0, 2) and not enough(79, 0, 2)
    print("power boundaries", count, "strict gains over degree one", gains)


def controls():
    edges = ((0, 1), (1, 2))
    key = ((0,), (1,))
    good = ((True, (0, 1)), (True, ()), (False, (1,)))
    assert accepts(3, edges, 1, key, good)  # Ignore the edge to 2.
    # Removing vertex 1 from the Hasse graph creates no edge from 0 to 2.
    ends = ((True, (0,)), (True, ()), (False, (2,)))
    assert accepts(3, edges, 0, ((0,), (2,)), ends)
    assert not accepts(3, edges, 0, key, good)
    assert not accepts(3, edges, 1, key, good[:1])
    assert not accepts(3, edges, 1, key, good[:2] + ((True, (1,)),))
    assert not accepts(3, edges, 1, key, good[:2] + ((False, (0,)),))
    for row in ((0,), (1,), (0, 1, 2), (0, 1, 1), (0, 1, 3)):
        assert not accepts(3, edges, 2, key, ((True, row),) + good[1:])
    assert not accepts(3, edges, 1, key, (good[0], (True, (0,)), good[2]))


if __name__ == "__main__":
    controls()
    cutoff_controls()
    power_controls()
    stats = Counter()
    for n, edges in cases():
        if n > 4:
            break
        compare(n, edges, stats)
    for edges in [(), tuple((i, i+1) for i in range(4)),
                  tuple(product(range(2), range(2, 5))), ((4, 0), (4, 1), (3, 2))]:
        compare(5, edges, stats)
    compare(6, tuple(product(range(3), range(3, 6))), stats)
    print("ternary tables", dict(sorted(stats.items())))
