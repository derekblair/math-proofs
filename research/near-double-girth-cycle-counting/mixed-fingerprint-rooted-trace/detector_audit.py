"""Independent exhaustive girth oracle for every labelled five-vertex graph."""
from itertools import combinations, permutations
from replay import short

n = 5
edges = list(combinations(range(n), 2))
cycle_sets = {
    h: {
        frozenset(tuple(sorted((v[j], v[(j+1) % h]))) for j in range(h))
        for v in permutations(range(n), h)
    }
    for h in range(3, n + 1)
}
checks = 0
for mask in range(1 << len(edges)):
    graph = {e for j, e in enumerate(edges) if (mask >> j) & 1}
    truth = next((h for h in cycle_sets if any(c <= graph for c in cycle_sets[h])), n+1)
    for limit in range(3, n+1):
        found = short(n, graph, limit)
        assert (found is not None) == (truth <= limit), (graph, limit, truth)
        if found is not None:
            assert any(found in cycle_sets[h] for h in range(3, limit+1))
        checks += 1
print(f'PASS {checks} graph/threshold pairs')
