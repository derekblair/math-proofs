"""Independent direct check of the 19-vertex two-hub attainment."""
from itertools import combinations

def edge(u, v):
    return tuple(sorted((u, v)))

selected = {(i, j) for i in range(8) for j in range(8, 12)}
selected |= {(0, j) for j in range(12, 16)} | {(1, j) for j in range(16, 19)}
ambient = selected | {(i, j) for i in range(12, 16) for j in range(16, 19)}
neighbors = {i: {j for j in range(19) if edge(i, j) in ambient} for i in range(19)}

def has_cycle(start, tail, used):
    if len(used) == 10:
        return start in neighbors[tail]
    return any(has_cycle(start, j, used | {j}) for j in neighbors[tail] - used if j > start)

assert len(ambient) == 51 and len(selected) == 39
assert max(map(len, neighbors.values())) == 8
assert all(set(e) & set(f) or any(edge(i, j) in ambient for i in e for j in f)
           for e, f in combinations(selected, 2))
assert not any(has_cycle(i, i, {i}) for i in neighbors)
print("19 vertices, 51 ambient edges, 39 selected edges, degree cap 8, 741 strong pairs, no C10")
