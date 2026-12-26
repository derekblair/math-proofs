"""Check supplied deletion lists, numerical pairs and counts on labelled orders."""

from collections import deque
from functools import lru_cache
from itertools import combinations, permutations


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def orders(n):
    """All labelled posets, deduplicating every transitive closure."""
    seen = set()
    for word in permutations(range(n)):
        for pairs in subsets(tuple(combinations(word, 2))):
            rel = set(pairs)
            for v in word:
                rel.update({(a, b) for a, i in rel if i == v for j, b in rel if j == v})
            key = frozenset(rel)
            if key not in seen:
                seen.add(key)
                yield key


def optima(n, rel):
    """Return the minimum jump number, multiplicity and union of optimal bump sets."""
    pred = [sum(1 << a for a, b in rel if b == v) for v in range(n)]

    @lru_cache(None)
    def visit(rest, last):
        if not rest:
            return 0, 1, 0
        best, count, union = n + 1, 0, 0
        for v in range(n):
            if not (rest >> v) & 1 or pred[v] & rest:
                continue
            cost, ways, edges = visit(rest ^ (1 << v), v)
            if last != n:
                if (last, v) in rel:
                    edges |= 1 << (n * last + v)
                else:
                    cost += 1
            if cost < best:
                best, count, union = cost, ways, edges
            elif cost == best:
                count += ways
                union |= edges
        return best, count, union

    result = visit((1 << n) - 1, n)
    visit.cache_clear()
    return result


def forest_diameter(n, edges, deleted):
    """Return None if a component has a cycle. Isolated vertices have diameter zero."""
    adj = {v: set() for v in range(n) if v not in deleted}
    for u, v in edges:
        if u in adj and v in adj:
            adj[u].add(v)
            adj[v].add(u)
    diameter = 0
    for s in adj:
        dist, queue = {s: 0}, deque([s])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        if sum(len(adj[v]) for v in dist) != 2 * (len(dist) - 1):
            return None
        diameter = max(diameter, max(dist.values()))
    return diameter


def main():
    posets = queries = tight = 0
    for n, expected in enumerate((1, 1, 3, 19, 219, 4231)):
        vertices = range(n)
        words = list(permutations(vertices))
        total = 0
        private = {(2*i, 2*i+1) for i in vertices}
        mask = sum(1 << (2*n*i + j) for i, j in private)
        for rel in orders(n):
            total += 1
            count = sum(all(w.index(i) < w.index(j) for i, j in rel) for w in words)
            covers = {(i, j) for i, j in rel
                      if not any((i, k) in rel and (k, j) in rel for k in vertices)}
            lifted = private | {(2*i, 2*j+1) for i, j in covers}
            assert optima(2*n, lifted) == (max(0, n-1), count, mask)
            for deletion in subsets(vertices):
                d = forest_diameter(n, covers, deletion)
                if d is None or d > 2:
                    continue
                doubled = [j for i in reversed(deletion) for j in (2*i, 2*i+1)]
                assert len(set(doubled)) == len(doubled) == 2 * len(deletion)
                assert all(0 <= j < 2*n for j in doubled)
                diameter = forest_diameter(2*n, lifted, doubled)
                assert diameter is not None and diameter <= 5
                queries += 1
                tight += diameter == 5
        assert total == expected
        posets += total
    assert tight > 0
    print(f"{posets} labelled posets, {queries} star deletion queries, "
          f"{tight} with lifted diameter five")


if __name__ == "__main__":
    main()
