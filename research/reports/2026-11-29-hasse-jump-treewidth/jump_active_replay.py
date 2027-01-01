"""Check the nonisolate table, restored certificates and the two cutoffs.

Use the actual vertex names through the search. Through three active
vertices compare each round with the literal product of all live cells.
Larger rounds skip impossible pairs using the earlier cardinality and
overlap tests. Costs and tree-machine executions are not replayed.
"""

from collections import Counter
from itertools import product

from jump_bag_signals_replay import check
from jump_bag_table_replay import accepts, automatic, enough, keys, pairs
from jump_decomposition_replay import cases, exact_width
from jump_solution_replay import reference, report_bit, width


def advance(n, edges, k, names, before, literal=False):
    m = len(names)
    after = {}
    for key in keys(m):
        interior, root = (tuple(names[x] for x in side) for side in key)
        leaf = ((True, root),)
        if accepts(n, edges, k, (interior, root), leaf):
            after[key] = leaf
            continue
        after[key] = ()
        choices = product(before, repeat=2) if literal else pairs(m, key)
        for a, b in choices:
            if not before.get(a) or not before.get(b):
                continue
            candidate = before[a] + before[b] + ((False, root),)
            if accepts(n, edges, k, (interior, root), candidate):
                after[key] = candidate
                break
    return after


def gate(d, t, n, m):
    i = 5*(t+1)+2
    q = (i+4)**(2*i+4)
    budget = (q*(n+1))**d
    r = budget
    for _ in range(m):
        r //= 3
    assert (r >= 1) == (3**m <= budget)
    return r >= 1


def compare(n, edges, stats):
    names = tuple(i for i in range(n) if any(i in e for e in edges))
    m = len(names)
    extra = tuple(rec for i in range(n) if i not in names
                  for rec in ((True, (i,)), (False, ())))
    graph = set(edges) | {(y, x) for x, y in edges}
    compact = {(names.index(x), names.index(y)) for x, y in graph}
    optimum = exact_width(m, compact)
    if n <= 5:
        assert exact_width(n, graph) == optimum
    guess, original = automatic(n, edges)
    assert guess <= optimum <= width(original)
    assert gate(1, guess, n, m)
    stats["newly enabled"] += not enough(n, guess)
    # Once k reaches m, no row of a valid local tape can exceed k+1.
    # Reuse that search for larger k on the large controls.
    limit = n if n <= 5 else m
    success = {}
    for k in range(limit+1):
        table = {}
        for _ in range(m+1):
            out = advance(n, edges, k, names, table)
            assert len(out) == 3**m
            if m <= 3:
                assert out == advance(n, edges, k, names, table, literal=True)
                stats["literal comparisons"] += 1
            stats["rounds"] += 1
            stats["cells"] += len(out)
            stats["failures"] += sum(not w for w in out.values())
            table = out
        expanded = (w + extra for w in table.values())
        tape = next((w for w in expanded if len(w) == 2*n+1
                     and check(n, edges, w) is not None and width(w) <= k), ())
        assert bool(tape) == (optimum <= k)
        if tape:
            assert reference(n, edges, tape) == width(tape)
            assert tape == table[(tuple(range(m)), ())] + extra
            assert check(n, edges, tape[:-1]) is None
        success[k] = tape
        stats["probes"] += 1
    least = sum(not success[min(k, limit)] for k in range(n))
    best = success[least]
    assert least == optimum == width(best)
    assert report_bit(n, edges, guess, least, best)
    stats["orders"] += 1
    stats["isolates"] += n-m
    stats["antichains"] += m == 0


def boundaries():
    count = gains = 0
    for d, t in product((0, 1, 2, 4), range(8)):
        i = 5*(t+1)+2
        q = (i+4)**(2*i+4)
        for n in (1, 39, 40, 80, 300, 2000, 10000):
            threshold, p = 0, 1
            while 3*p <= (q*(n+1))**d:
                threshold += 1
                p *= 3
            for m in {0, min(n, threshold), min(n, threshold+1), n}:
                enabled = gate(d, t, n, m)
                assert enabled or not enough(n, t, d)
                gains += enabled and 3**m > q**d
                for w in (t, 5*(t+1)):
                    u = (w+2)**(w+1)*(n+1)
                    assert enabled or 3**m > u**d
                    assert not enabled or 3**m <= u**(73*d)
                count += 1
    assert gains > 0
    print("guard comparisons", count, "gains from vertex factor", gains)


if __name__ == "__main__":
    stats = Counter()
    for n, edges in cases():
        if n > 5:
            break
        if len({x for e in edges for x in e}) <= 4:
            compare(n, edges, stats)
    for n, edges in [(40, ()), (50, ((49, 2),)), (64, ((4, 1), (57, 48))),
                     (80, tuple(product((0, 78), (21, 67))))]:
        compare(n, edges, stats)
    print("nonisolates", dict(sorted(stats.items())))
    boundaries()
