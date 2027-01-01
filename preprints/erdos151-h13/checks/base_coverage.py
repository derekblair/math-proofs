"""Independent replay of the degree-constrained trees and fixed-base coverage.

Uses ordinary sets and graph adjacency. Read only literal data from the
mirrored Lean sources. Run frozen_extensions.py separately for the earlier
23 proofs, whose edge lists also enter the coverage check here.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parents[3] / "lean" / "MathProofs" / "Erdos151"
V = range(34)
COLORS = range(6)
EMPTY = (frozenset(),) * 6


def read(suffix):
    return (SOURCE / ("Ramsey" + suffix + ".lean")).read_text()


def literal(source, left, right):
    return literal_eval(source.split(left, 1)[1].split(right, 1)[0].strip())


def need(graph, x, y):
    return x != y and y not in graph[x] and graph[x].isdisjoint(graph[y])


def extend(graph, edges):
    g = [row.copy() for row in graph]
    for x, y in edges:
        if not need(g, x, y) or max(len(g[x]), len(g[y])) >= 8:
            return None
        g[x].add(y)
        g[y].add(x)
    return g


def parse_tree(source):
    """Read the restricted constructor syntax emitted for the smaller trees."""
    tokens = iter(re.findall(r"\.\w+|\d+|if|else", source))

    def node():
        tag = next(tokens)
        a, b = int(next(tokens)), int(next(tokens))
        if tag == ".demand":
            k, children = int(next(tokens)), {}
            word = next(tokens)
            while word == "if":
                i = int(next(tokens))
                assert i not in children
                children[i] = node()
                assert next(tokens) == "else"
                word = next(tokens)
            assert word == ".unused"
            return tag, a, b, k, children
        if tag == ".split":
            return tag, a, b, node(), node()
        if tag == ".hit":
            return tag, a, b, [int(next(tokens)) for _ in range(8)]
        assert tag == ".cross"
        return tag, a, b

    tree = node()
    assert next(tokens, None) is None
    return tree


def packet(data):
    stack = []
    for code in data:
        assert code >= 0
        if code < 204:
            right, left = stack.pop(), stack.pop()
            stack.append((".split", *divmod(code, 34), left, right))
        elif code < 408:
            stack.append((".cross", *divmod(code - 204, 34)))
        else:
            word, marks = divmod(code, 36)
            vertices = []
            for _ in range(8):
                word, v = divmod(word, 64)
                vertices.append(v)
            assert word == 0
            stack.append((".hit", *divmod(marks, 6), vertices))
    assert len(stack) == 1
    return stack[0]


def large_tree():
    """Generate all canonical choices independently of the assembly proof."""
    parts = {}
    for suffix in ("First", "Next", "Final"):
        for case in read("Packet" + suffix).split("\nnoncomputable def code")[1:]:
            key = case.split()[0]
            assert key not in parts
            parts[key] = packet(literal(case, ":= ", "\n\n"))
    assert len(parts) == 15
    pairs = [(1, 7), (13, 19), (5, 21), (15, 25)]

    def grow(prefix):
        if len(prefix) == len(pairs):
            return parts.pop(prefix)
        k = 1 + max(map(int, prefix), default=-1)
        return (".demand", *pairs[len(prefix)], k,
                {i: grow(prefix + str(i)) for i in range(k + 1)})

    result = grow("")
    assert not parts
    return result


def put(rows, a, vertices):
    return rows[:a] + (rows[a] | vertices,) + rows[a + 1:]


def replay(graph, tree, counts):
    def visit(node, yes, no):
        def excluded(i, x):
            return (x in no[i] or not graph[x].isdisjoint(yes[i]) or
                    (x not in yes[i] and
                     len(graph[x]) + sum(x in s for s in yes) >= 9))

        tag, a, b, *rest = node
        counts[tag] += 1
        if tag == ".demand":
            k, cases = rest
            assert need(graph, a, b) and k in COLORS
            if k < 5:
                assert all(not yes[i] and not no[i] for i in range(k, 6))
            viable = {i for i in range(k + 1)
                      if not excluded(i, a) and not excluded(i, b)}
            assert viable == cases.keys()
            for i in viable:
                visit(cases[i], put(yes, i, {a, b}), no)
        elif tag == ".split":
            assert a in COLORS and b in V
            visit(rest[0], put(yes, a, {b}), no)
            visit(rest[1], yes, put(no, a, {b}))
        elif tag == ".hit":
            vertices = set(rest[0])
            assert a in COLORS and b in COLORS and a != b
            assert len(vertices) == 8 and vertices <= set(V)
            assert all(graph[x].isdisjoint(vertices) for x in vertices)
            assert all(excluded(i, x) for x in vertices for i in (a, b))
        else:
            assert tag == ".cross" and a in COLORS and b in V
            assert all(excluded(a, x) for x in graph[b] | {b})

    visit(tree, EMPTY, EMPTY)


def branch_trees():
    for suffix in ("TwoExtra", "ThreeExtra", "Heavy", "Deep"):
        for case in read(suffix).split("theorem excludeBranch")[1:]:
            edges = literal(case, "Excluded34 ", " :=")
            tree = case.split("(t :=", 1)[1].split("(by decide", 1)[0]
            yield edges, parse_tree(tree)
    yield [(11, 16), (2, 18), (4, 23)], large_tree()


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    masks = literal(read("34"), "def base34 : List ℕ :=", "def augmented34")
    base = [{j for j in V if m >> j & 1} for m in masks]
    assert len(base) == 34 and sum(map(len, base)) == 258
    assert all(x not in base[x] and len(base[x]) in (7, 8) for x in V)
    assert all(x in base[y] and base[x].isdisjoint(base[y])
               for x in V for y in base[x])
    earlier = [literal_eval(e) for s in ("Additions", "PartialBasis")
               for e in re.findall(r"\((\[\(\d+,\d+\).*?\]),\s*⟨fun", read(s))]
    assert len(earlier) == 23
    counts = Counter()
    new = []
    for edges, tree in branch_trees():
        graph = extend(base, edges)
        assert graph is not None
        replay(graph, tree, counts)
        new.append(edges)
    assert len(new) == 30
    print("Additional proofs", len(new), "visited nodes", dict(counts))

    pairs = [e for e in combinations(V, 2) if need(base, *e)]
    assert len(pairs) == 13
    rotations = literal(read("Orbit"), "List (List (Fin 34)) :=", "def rotate34")
    assert len(rotations) == 6
    for p in rotations:
        assert sorted(p) == list(V)
        assert all({p[x] for x in base[y]} == base[p[y]] for y in V)
    for k, expected in [(2, (15, 66)), (3, (38, 166))]:
        eligible = {frozenset(f) for f in combinations(pairs, k)
                    if extend(base, f) is not None}
        covered = set()
        total = 0
        for edges in earlier + new:
            if len(edges) != k:
                continue
            total += 1
            orbit = {frozenset(tuple(sorted((p[x], p[y]))) for x, y in edges)
                     for p in rotations}
            assert covered.isdisjoint(orbit)
            covered.update(orbit)
        assert eligible == covered and (total, len(eligible)) == expected
        print(129 + k, "edges, representatives", total, "covered", len(covered),
              "degree violations", len(list(combinations(pairs, k))) - len(eligible))


if __name__ == "__main__":
    main()
