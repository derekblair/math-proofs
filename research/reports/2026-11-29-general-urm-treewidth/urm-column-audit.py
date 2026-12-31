"""Emit raw packet fixtures or audit their serialized Lean groupings.

Run without arguments for binary strings, one per line. Pass the Lean
JSONL output as the only argument to check typed fields and tree widths.
Some cases test framing and grouping outside the simple-graph promise.
"""
from collections import Counter
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys


groups = run_path(str(Path(__file__).with_name("urm-group-audit.py")))
separator = groups["separator"]


def cases():
    # Empty and padded headers. A single sign bit represents either -1 or 0.
    yield 0, 0, [], ""
    yield 19, 7, [], "000"
    for required, allowed, weight in product((0, 1), (0, 1), (-1, 0)):
        yield 0, 0, [(0, 0, required, allowed, weight)], "01100"
    # Preserve identical rows, repeated endpoints with unequal payloads,
    # both orientations, and a loop in the same nontrivial grouping.
    yield 5, 3, [
        (3, 1, 0, 1, -8), (1, 3, 1, 0, 7), (3, 1, 0, 1, -8),
        (3, 1, 1, 1, 0), (4, 4, 0, 0, -1), (4, 3, 1, 0, 2),
        (5, 0, 1, 1, -3), (0, 1, 0, 1, 3),
    ], "111001"
    yield 257, 129, [
        (2**257-1, 0, 1, 1, -2**129), (2**256+1, 2**257-1, 0, 1, 2**129-1),
    ], "1" * 73
    # All labelled five-vertex graphs and five sparse-label instances.
    for i, edges in enumerate(groups["cases"]()):
        p = max((v.bit_length() for edge in edges for v in edge), default=0) + i % 3
        w = i % 9
        weights = (-2**w, -1, 0, 2**w-1)
        rows = [(u, v, (i+j) % 2, (i+j)//2 % 2, weights[(i+3*j) % 4])
                for j, (u, v) in enumerate(edges)]
        yield p, w, rows, ("", "0", "10011", "00010111")[i % 4]


def wire(p, w, rows, suffix):
    def bits(x, width):
        return "".join(str((x >> i) & 1) for i in range(width))

    header = "".join("1" * n + "0" for n in (p, w, len(rows)))
    body = "".join(bits(x, p) + bits(y, p) + str(req) + str(allow) + bits(cost, w+1)
                   for x, y, req, allow, cost in rows)
    return header + body + suffix


def inspect(tree, leaves):
    """Collect records bottom up, then measure with actual outside sets."""
    if not isinstance(tree, list):
        raise ValueError("expected a nonempty subtree")
    if len(tree) == 5 and all(type(v) is int for v in tree):
        leaves[tuple(tree)] += 1
        endpoints = set(tree[:2])
        return endpoints, lambda outside: len(endpoints)
    if len(tree) != 2:
        raise ValueError("expected a record or binary fork")
    left, first = inspect(tree[0], leaves)
    right, second = inspect(tree[1], leaves)

    def capacity(outside):
        junction = (left & right) | (outside & (left | right))
        return max(len(junction), first(outside | right), second(outside | left))

    return left | right, capacity


def check(case, line):
    p, w, rows, suffix = case
    a, b, tail, trials, k, width, tree = json.loads(line)
    if not all(type(v) is int for v in (a, b, trials, k, width)):
        raise ValueError("expected integer dimensions and counts")
    if (a, b, tail) != (p, w, suffix):
        raise ValueError("width fields or suffix changed")
    leaves = Counter()
    measured = 0 if tree is None else max(0, inspect(tree, leaves)[1](set()) - 1)
    if leaves != Counter(rows):
        raise ValueError("record multiset changed")
    if width != measured:
        raise ValueError(f"reported width {width}, measured {measured}")

    # Duplicates and orientations collapse for elimination only. A loop
    # requires its vertex to appear but adds no neighbor during elimination.
    names = sorted({v for row in rows for v in row[:2]})
    n = len(names)
    adj = [0] * n
    for x, y, *_ in rows:
        if x != y:
            u, v = names.index(x), names.index(y)
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    t = separator.optimum(tuple(adj))
    if not (1 <= k <= t+1 and t <= width <= 4*k):
        raise ValueError(f"guess {k}, width {width}, optimum {t}")
    if not (0 <= trials <= k*n*3**(3*k+1)) or (trials == 0) != (n <= 4):
        raise ValueError(f"unexpected trial count {trials}")
    return k


def main():
    if len(sys.argv) == 1:
        for case in cases():
            print(wire(*case))
        return
    [output] = sys.argv[1:]
    guesses = Counter()
    with open(output) as source:
        for i, (case, line) in enumerate(zip(cases(), source, strict=True), 1):
            try:
                guesses[check(case, line)] += 1
            except (ValueError, TypeError) as exc:
                raise ValueError(f"fixture {i}: {exc}") from exc
    print("PASS Lean packet columns, typed records, suffixes and groupings",
          guesses.total(), dict(guesses))


if __name__ == "__main__":
    main()
