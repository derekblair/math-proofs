"""Construct an even-weight path or a 2k-weight cycle in a 1/2-weighted complete graph."""
from itertools import combinations
from random import Random

def path_weight(weight, path):
    return sum(weight[a][b] for a, b in zip(path, path[1:]))

def even_path(weight, pool, target):
    assert target > 0 and target % 2 == 0 and len(pool) >= target + 1
    path = [min(pool)]
    unused = set(pool) - set(path)
    total = 0
    while total < target:
        end = path[-1]
        nxt = next((x for x in sorted(unused) if total + weight[end][x] <= target), None)
        if nxt is None:
            break
        total += weight[end][nxt]
        path.append(nxt)
        unused.remove(nxt)
    if total == target:
        return path
    assert total == target - 1
    for _ in range(len(path)):
        a, b = path[0], path[-1]
        for x in sorted(unused):
            if weight[a][x] == 1:
                return [x] + path
            if weight[b][x] == 1:
                return path + [x]
        x = min(unused)
        if weight[a][path[1]] == 1:
            return path[1:] + [x]
        if weight[path[-2]][b] == 1:
            return [x] + path[:-1]
        path = path[1:] + [x]
        unused.remove(x)
        unused.add(a)
    raise AssertionError("odd weight needs an incident light edge after shifting")

def cycle_2k(weight):
    n = len(weight)
    assert n >= 5 and n % 2 == 1
    k = (n + 1) // 2
    a, b = next((a, b) for a, b in combinations(range(n), 2) if weight[a][b] == 2)
    p = [a, b]
    outside = set(range(n)) - set(p)
    while len(p) < k:
        left = next((x for x in sorted(outside) if weight[p[0]][x] == 2), None)
        if left is not None:
            p = [left] + p
            outside.remove(left)
            continue
        right = next((x for x in sorted(outside) if weight[p[-1]][x] == 2), None)
        if right is None:
            break
        p.append(right)
        outside.remove(right)
    if len(p) < k:
        return p + even_path(weight, outside, 2 * (k - len(p)))
    if weight[p[0]][p[-1]] == 2:
        return p
    x = min(outside)
    for i, (u, v) in enumerate(zip(p, p[1:]), 1):
        if weight[x][u] != weight[x][v]:
            return p[:i] + [x] + p[i:]
    return (p[:-1] if weight[x][p[0]] == 2 else p) + [x]

def make(n, bits):
    w = [[0] * n for _ in range(n)]
    for (a, b), bit in zip(combinations(range(n), 2), bits):
        w[a][b] = w[b][a] = 1 + bit
    return w

def check_cycle(w):
    c = cycle_2k(w)
    assert len(c) >= 3 and len(set(c)) == len(c)
    assert all(0 <= v < len(w) for v in c)
    assert path_weight(w, c + c[:1]) == len(w) + 1

def check_path(w, s):
    p = even_path(w, set(range(len(w))), s)
    assert len(set(p)) == len(p) and all(0 <= v < len(w) for v in p)
    assert path_weight(w, p) == s

if __name__ == "__main__":
    fixed = randomized = paths = 0
    n = 5
    for mask in range(1 << 10):
        w = make(n, ((mask >> i) & 1 for i in range(10)))
        for s in (2, 4):
            check_path(w, s)
            paths += 1
        if mask:
            check_cycle(w)
            fixed += 1
    rng = Random(73317)
    for n in (7, 9, 13, 17, 25, 31, 63):
        m = n * (n - 1) // 2
        for density in (0.005, 0.025, 0.1, 0.3, 0.5, 0.8, 0.98, 1.0):
            for _ in range(120):
                bits = [int(rng.random() < density) for _ in range(m)]
                bits[rng.randrange(m)] = 1
                w = make(n, bits)
                check_cycle(w)
                randomized += 1
                check_path(w, 2 * rng.randrange(1, (n + 1) // 2))
                paths += 1
    print(f"weight checks passed: {fixed} exhaustive cycles, {randomized} seeded cycles, {paths} even paths")
