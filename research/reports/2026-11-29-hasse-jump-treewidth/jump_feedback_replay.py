"""Test paired and arbitrary deletions, and both bounds on the minimum."""

from collections import Counter

from jump_modulator_replay import forest_diameter, orders


def forests(n, edges):
    """Leaf stripping on all induced subgraphs, indexed by survivors."""
    adj = [0] * n
    for x, y in edges:
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    ok = bytearray(1 << n)
    ok[0] = 1
    for mask in range(1, len(ok)):
        bits = mask
        while bits:
            bit = bits & -bits
            if (adj[bit.bit_length()-1] & mask).bit_count() <= 1:
                ok[mask] = ok[mask ^ bit]
                break
            bits ^= bit
    return ok


def minimum(n, table):
    return n - max(mask.bit_count() for mask, ok in enumerate(table) if ok)


def check(n, covers, stats):
    vertices = range(n)
    lift = {(2*x, 2*x+1) for x in vertices} | {(2*x, 2*y+1) for x, y in covers}
    small = forests(n, covers)
    large = forests(2*n, lift)
    u, v = minimum(n, small), minimum(2*n, large)
    assert u <= v <= 2*u
    stats["orders"] += 1
    stats["positive lower equality"] += 0 < u == v
    stats["positive upper equality"] += 0 < 2*u == v
    for mask, ok in enumerate(small):
        deleted = [x for x in vertices if not (mask >> x) & 1]
        diameter = forest_diameter(n, covers, deleted)
        paired = sum(3 << (2*x) for x in vertices if (mask >> x) & 1)
        assert ok == large[paired] == (diameter is not None)
        stats["paired tests"] += 1
        if diameter is None:
            stats["cycles"] += 1
            continue
        if diameter > 2:
            stats["nonstar forests"] += 1
            continue
        residual = {(x, y) for x, y in covers if x not in deleted and y not in deleted}
        uniform = not ({a for a, _ in residual} & {b for _, b in residual})
        d = forest_diameter(2*n, lift, [i for x in deleted for i in (2*x, 2*x+1)])
        assert d <= 5 and (d <= 4) == uniform
        stats["uniform"] += uniform
        stats["diameter four"] += d == 4
        stats["diameter five"] += d == 5
    for mask, ok in enumerate(large):
        if ok:
            # A vertex survives projection only if both copies survive.
            projection = sum(1 << x for x in vertices if (mask >> (2*x)) & 3 == 3)
            assert small[projection]
            assert n - projection.bit_count() <= 2*n - mask.bit_count()
    stats["arbitrary tests"] += len(large)
    stats["forests projected"] += sum(large)
    return u, v


def main():
    stats = Counter()
    for n in range(6):
        for rel in orders(n):
            covers = {(x, y) for x, y in rel
                      if not any((x, z) in rel and (z, y) in rel for z in range(n))}
            check(n, covers, stats)
    assert stats["orders"] == 4474
    # One diamond, then two diamonds sharing the top of one and bottom of the other.
    lower = {(0, 1), (0, 2), (1, 3), (2, 3)}
    upper = {(3+x, 3+y) for x, y in lower}
    assert check(4, lower, stats) == (1, 1)
    assert check(7, lower | upper, stats) == (1, 2)
    assert stats["nonstar forests"] and stats["diameter four"] and stats["diameter five"]
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
