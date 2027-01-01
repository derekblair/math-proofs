"""Replay the additional 34-vertex certificates and measure fixed-base coverage.

Run in the mirrored tree with Python 3 and assertions enabled. Only the
literal graph data and demands in the indicated Lean files are parsed.
No assertion about the completeness of a graph census enters the replay.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parents[3] / "lean" / "MathProofs" / "Erdos151"
VERTICES = range(34)
MARKS = range(6)


def base_graph():
    text = (SOURCE / "Ramsey34.lean").read_text()
    masks = literal_eval(text.split("def base34 : List ℕ :=")[1].split("def augmented34")[0].strip())
    assert len(masks) == 34 and all(0 <= mask < 2**34 for mask in masks)
    graph = [{j for j in VERTICES if mask >> j & 1} for mask in masks]
    assert sum(map(len, graph)) == 258
    assert all(i not in graph[i] and len(graph[i]) <= 8 for i in VERTICES)
    assert all((j in graph[i]) == (i in graph[j]) for i, j in combinations(VERTICES, 2))
    assert all(graph[i].isdisjoint(graph[j]) for i in VERTICES for j in graph[i])
    return graph


def demand(graph, i, j):
    return i != j and j not in graph[i] and graph[i].isdisjoint(graph[j])


def enlarge(base, edges):
    graph = [row.copy() for row in base]
    for i, j in edges:
        assert i in VERTICES and j in VERTICES
        if not demand(graph, i, j) or max(len(graph[i]), len(graph[j])) >= 8:
            return None
        graph[i].add(j)
        graph[j].add(i)
    return graph


def replay(graph, seed, steps):
    def conflict(left, right):
        return any(graph[x] & right for x in left)

    def pair(i, j):
        assert i in VERTICES and j in VERTICES and demand(graph, i, j)
        return {i, j}

    rows = [pair(i, j) for i, j in seed]
    assert all(conflict(a, b) for a, b in combinations(rows, 2))
    states = [rows + [set() for _ in range(6 - len(rows))]]
    for step in re.split(r",\s*(?=\.)", steps[1:-1]):
        kind, a, b, *rest = step.split(maxsplit=3)
        a, b = int(a), int(b)
        if kind == ".pair":
            assert not rest
            moves = [(j, pair(a, b)) for j in MARKS]
        else:
            assert kind == ".eight" and len(rest) == 1 and a != b and a in MARKS and b in MARKS
            independent = set(literal_eval(rest[0]))
            assert len(independent) == 8 and independent.issubset(VERTICES)
            assert not conflict(independent, independent)
            moves = [(j, {x}) for j in (a, b) for x in independent]
        states = [s[:j] + [s[j] | add] + s[j+1:]
                  for s in states for j, add in moves if not conflict(s[j], add)]
    assert not states


def certificates(base, module, slots, count):
    text = (SOURCE / (module + ".lean")).read_text()
    pattern = (r"\((\[\(.*?\)\]),\s+⟨fun i => \((\[\(.*?\)\]) : List "
               r"\(Fin 34 × Fin 34\)\)\[i.val\]\?.getD \(0,0\),\s*(\[\..*?\])⟩\)")
    records = re.findall(pattern, text, re.DOTALL)
    assert len(records) == count
    for added, named, steps in records:
        edges, seed = literal_eval(added), literal_eval(named)
        assert len(seed) == slots and len(edges) in (2, 3)
        graph = enlarge(base, edges)
        assert graph is not None
        replay(graph, seed, steps)
        yield len(edges), graph


def isomorphic(left, right):
    """Refine colors jointly and individualize one tied class at a time."""
    def signatures(graph, colors):
        return [(colors[i], tuple(sorted(colors[j] for j in graph[i]))) for i in VERTICES]

    def search(a, b):
        while True:
            x, y = signatures(left, a), signatures(right, b)
            if Counter(x) != Counter(y):
                return False
            ids = {sig: i for i, sig in enumerate(sorted(set(x)))}
            stable = len(set(a)) == len(ids)
            a, b = [ids[t] for t in x], [ids[t] for t in y]
            if stable:
                break
        if len(ids) == 34:
            perm = [b.index(t) for t in a]
            return all({perm[j] for j in left[i]} == right[perm[i]] for i in VERTICES)
        _, color = min((n, t) for t, n in Counter(a).items() if n > 1)
        a[a.index(color)] = 34
        for j in VERTICES:
            if b[j] == color:
                fresh = b.copy()
                fresh[j] = 34
                if search(a, fresh):
                    return True
        return False

    return search([0] * 34, [0] * 34)


def main():
    base = base_graph()
    pairs = [e for e in combinations(VERTICES, 2) if demand(base, *e)]
    assert len(pairs) == 13
    checked = list(certificates(base, "RamseyAdditions", 6, 11))
    checked.extend(certificates(base, "RamseyPartialBasis", 5, 12))
    for k, expected in [(2, (11, 54, 12)), (3, (12, 66, 100))]:
        targets = [g for n, g in checked if n == k]
        assert all(not isomorphic(g, h) for g, h in combinations(targets, 2))
        counts = Counter()
        for edges in combinations(pairs, k):
            graph = enlarge(base, edges)
            if graph is not None:
                counts[any(isomorphic(graph, g) for g in targets)] += 1
        observed = len(targets), counts[True], counts[False]
        assert observed == expected
        print(129 + k, "edges, certificates / matched / unmatched", observed)


if __name__ == "__main__":
    main()
