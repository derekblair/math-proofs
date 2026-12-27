"""Check the numerical bag lists and the feedback-size test on thin tables."""

from collections import Counter
from itertools import product

from jump_has_tw_eth_c6_replay import unweighted_c6_poset
from jump_thin_replay import hits, instance, largest_dag, lifted
from jump_thin_tape_replay import build, maximum_sets, stamp


def endpoints(q, m, n, arcs):
    """Return closed intervals in source order and in six-cycle matrix order."""
    core = 2*q + 1
    a = len(arcs)
    source = []
    for i in range(n):
        if i < core:
            source.append((0, m))
        else:
            c = (i-core) // (2*q)
            source.append((c, c))

    target = []
    for v in range(2*n + 4*a):
        lo, _ = stamp(q, n, arcs, v)
        i = v // 2
        hi = source[i][1]*(a+1) + a if i < n else lo
        target.append((lo, hi))
    return source, target


def path(intervals):
    last = max(lo for lo, _ in intervals)
    return [[v for v, (lo, hi) in enumerate(intervals) if lo <= t <= hi]
            for t in range(last+1)]


def inspect(bags, reference, edges, bound, kind, stats):
    """Reconstruct occurrences from the output and compare to semantic intervals."""
    assert len(bags) == 1 + max(lo for lo, _, _ in reference)
    seen = [set() for _ in reference]
    for t, bag in enumerate(bags):
        assert bag == sorted(set(bag))
        assert len(bag) == len({reference[v][2] for v in bag})
        for v in bag:
            seen[v].add(t)
    for times, (lo, hi, _) in zip(seen, reference):
        assert times and times == set(range(lo, min(hi+1, len(bags))))
    for x, y in edges:
        assert not seen[x].isdisjoint(seen[y])
    width = max(map(len, bags)) - 1
    assert width <= bound
    stats[kind + " bags"] += len(bags)
    stats[kind + " edges"] += len(edges)
    stats[kind + " tight"] += int(width == bound)
    stats[kind + " max width"] = max(stats[kind + " max width"], width)


def check(q, table, stats):
    m = len(table)
    sets = [[code-1 if code else None for code in row] for row in table]
    n, arcs = build(q, table)
    expected, intervals = instance(q, sets)
    assert arcs == expected and n == len(intervals)
    source, target = endpoints(q, m, n, arcs)
    reference = lifted(expected, intervals, 4*q+1)
    assert source == [(lo, hi) for lo, hi, _ in intervals]
    assert target == [(lo, hi) for lo, hi, _ in reference]
    inspect(path(source), intervals, arcs, 4*q, "source", stats)
    adj = unweighted_c6_poset(n, arcs)
    edges = [(2*i, 2*j+1) for i, row in enumerate(adj) for j in row]
    bags = path(target)
    inspect(bags, reference, edges, 8*q+5, "target", stats)
    assert len(bags) <= (m+1)*(len(arcs)+1)
    stats["target max length"] = max(stats["target max length"], len(bags))
    stats["truncated tails"] += int(max(hi for _, hi in target) >= len(bags))

    # Cycle branching and decreasing-size subset enumeration must agree.
    deleted = n - len(largest_dag(n, arcs))
    assert deleted == n - len(next(maximum_sets(n, arcs)))
    quota = 2*q + 1 + 2*m
    yes = hits(q, sets)
    assert (deleted + quota == n) == yes
    stats["yes" if yes else "no"] += 1
    stats["zero rows"] += int(q == 0)
    stats["quota exceeds n"] += int(quota > n)
    stats["tables"] += 1


def main():
    stats = Counter()
    for q, limit in enumerate((3, 4, 2, 1)):
        rows = tuple(product(range(q+1), repeat=q))
        for m in range(limit+1):
            for table in product(rows, repeat=m):
                check(q, table, stats)
    check(2, [(2, 0), (2, 1), (0, 2)], stats)
    check(2, [(1, 0), (2, 0), (0, 2)], stats)
    assert stats["tables"] == 193 and stats["zero rows"] == 4
    assert stats["target tight"] and stats["quota exceeds n"]
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
