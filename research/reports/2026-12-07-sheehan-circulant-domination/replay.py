#!/usr/bin/env python3
from itertools import combinations

def independent_masks(n):
    def rec(i, mask):
        if i == n:
            if not ((mask & 1) and ((mask >> (n - 1)) & 1)):
                yield mask
            return
        yield from rec(i + 1, mask)
        if i == 0 or not ((mask >> (i - 1)) & 1):
            yield from rec(i + 1, mask | (1 << i))
    return rec(0, 0)

for k in (3, 4, 5, 6):
    n = 4 * k
    weak = strong = 0
    for mask in independent_masks(n):
        if not mask:
            continue
        chosen = [(mask >> i) & 1 for i in range(n)]
        uncovered = [i for i in range(n) if not chosen[i]
                     and not chosen[(i-k) % n] and not chosen[(i+k) % n]]
        strong += not uncovered
        weak += not any(chosen[(i-1) % n] or chosen[(i+1) % n]
                        for i in uncovered)
    assert bool(weak) == bool(strong) == bool(k % 2)
    print(f"k={k} weak={weak} strong={strong}")

checks = 0
for k in (4, 6, 8, 10):
    n = 4 * k
    neighbors = [{(i + d) % n for d in (-1, 1, -k, k)} for i in range(n)]
    assert all(len(row) == 4 for row in neighbors)
    for s in range(4):
        for deleted in combinations(range(n), s):
            available = set(range(n)) - set(deleted)
            queue = [min(available)]
            seen = set(queue)
            for x in queue:
                more = (neighbors[x] & available) - seen
                seen.update(more)
                queue.extend(more)
            assert seen == available
            checks += 1
    cycle = [0] + list(range(k, 0, -1)) + list(range(k + 1, n))
    assert set(cycle) == set(range(n)) and len(cycle) == n
    assert all(y in neighbors[x] for x, y in zip(cycle, cycle[1:] + cycle[:1]))
    assert cycle != list(range(n))
assert checks == 19212
print(f"vertex-deletion checks: {checks}; second cycles: 4")
