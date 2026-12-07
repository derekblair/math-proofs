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

# Four-component test that requires at least three red-edge replacements.
n = 16
cycles = [(1,13,3,12), (7,9,5,2), (0,4,11,6), (15,8,14,10)]
assert sorted(v for row in cycles for v in row) == list(range(n))
red = [{(i-1) % n, (i+1) % n} for i in range(n)]
green = [set() for i in range(n)]
for row in cycles:
    for a, b in zip(row, row[1:] + row[:1]):
        green[a].add(b)
        green[b].add(a)
assert all(len(green[i]) == 2 and not red[i] & green[i] for i in range(n))
g = [red[i] | green[i] for i in range(n)]
deleted_checks = 0
for s in range(4):
    for deleted in combinations(range(n), s):
        alive = set(range(n)) - set(deleted)
        frontier = [min(alive)]
        seen = set(frontier)
        for a in frontier:
            expand = (g[a] & alive) - seen
            seen.update(expand)
            frontier.extend(expand)
        assert seen == alive
        deleted_checks += 1
assert deleted_checks == 697
checked_masks = 0
for mask in independent_masks(n):
    if mask:
        marker = {i for i in range(n) if (mask >> i) & 1}
        assert any((red[i] & marker) and not (green[i] & marker)
                   for i in range(n) if i not in marker)
        checked_masks += 1
assert checked_masks == 2206
hist = [0] * (n+1)
def hamilton(path, seen, green_count):
    a = path[-1]
    if len(path) == n:
        if 0 in g[a] and path[1] < a:
            hist[green_count + (0 in green[a])] += 1
        return
    for b in g[a] - seen:
        hamilton(path + (b,), seen | {b}, green_count + (b in green[a]))
hamilton((0,), {0}, 0)
assert hist == [1,0,0,9,18,14,96,140,70,127,115,12,12,0,0,0,0]
alt = (0,1,2,3,4,5,6,7,9,10,11,12,13,14,8,15)
assert sorted(alt) == list(range(n))
steps = list(zip(alt, alt[1:] + alt[:1]))
assert all(b in g[a] for a, b in steps)
assert sum(b in green[a] for a, b in steps) == 3
print(f"no-two-edge witness: {deleted_checks} deletions, {checked_masks} masks, histogram {hist}")

# Four-component test that requires at least four red-edge replacements.
n = 16
cycles = [(0,6,14,4), (1,15,2,13), (5,8,3,11), (10,12,9,7)]
assert sorted(v for row in cycles for v in row) == list(range(n))
red = [{(i-1) % n, (i+1) % n} for i in range(n)]
green = [set() for i in range(n)]
for row in cycles:
    for a, b in zip(row, row[1:] + row[:1]):
        green[a].add(b)
        green[b].add(a)
assert all(len(green[i]) == 2 and not red[i] & green[i] for i in range(n))
g = [red[i] | green[i] for i in range(n)]
deleted_checks = 0
for s in range(4):
    for deleted in combinations(range(n), s):
        alive = set(range(n)) - set(deleted)
        frontier = [min(alive)]
        seen = set(frontier)
        for a in frontier:
            expand = (g[a] & alive) - seen
            seen.update(expand)
            frontier.extend(expand)
        assert seen == alive
        deleted_checks += 1
assert deleted_checks == 697
checked_masks = 0
for mask in independent_masks(n):
    if mask:
        marker = {i for i in range(n) if (mask >> i) & 1}
        assert any((red[i] & marker) and not (green[i] & marker)
                   for i in range(n) if i not in marker)
        checked_masks += 1
assert checked_masks == 2206
hist = [0] * (n+1)
def hamilton(path, seen, green_count):
    a = path[-1]
    if len(path) == n:
        if 0 in g[a] and path[1] < a:
            hist[green_count + (0 in green[a])] += 1
        return
    for b in g[a] - seen:
        hamilton(path + (b,), seen | {b}, green_count + (b in green[a]))
hamilton((0,), {0}, 0)
assert hist == [1,0,0,0,4,43,89,90,48,48,96,76,12,0,0,0,0]
alt = (0,1,2,15,14,13,12,11,10,9,7,8,3,4,5,6)
assert sorted(alt) == list(range(n))
steps = list(zip(alt, alt[1:] + alt[:1]))
assert all(b in g[a] for a, b in steps)
assert sum(b in green[a] for a, b in steps) == 4
print(f"no-three-edge witness: {deleted_checks} deletions, {checked_masks} masks, histogram {hist}")
