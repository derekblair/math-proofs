"""Independently validate serialized Lean trees and run signed tables on their shapes.

urm-bit-pass-check.sh writes one line per graph and invokes the Lean serializer.
A second invocation of this script checks each returned line in the same order.
Supply addresses.jsonl after groups.jsonl to run the tables on the decoded
physical preorders in the graph prefix of the address receipts.
"""
from collections import Counter
from contextlib import nullcontext
from itertools import combinations
import json
from pathlib import Path
from random import Random
from runpy import run_path
from types import SimpleNamespace
import sys

from urm_nice import normalize

packet = run_path(str(Path(__file__).with_name("urm-packet-histogram-audit.py")))
separator = packet["separator"]


def cases():
    rng = Random(19784)
    pairs = list(combinations(range(5), 2))
    for code in range(1024):
        edges = [e for i, e in enumerate(pairs) if code >> i & 1]
        rng.shuffle(edges)
        yield [e if rng.getrandbits(1) else e[::-1] for e in edges]
    labels = [2**256 + 37*i for i in range(10)]
    for graph in [
        [(i, i+1) for i in range(9)],
        [(0, i) for i in range(1, 10)],
        [(2*i, 2*i+1) for i in range(5)],
        [(i, (i+1) % 8) for i in range(8)],
        [(i, i+1) for i in range(7)] + [(0, 2), (3, 5), (5, 7)],
    ]:
        yield [(labels[x], labels[y]) for x, y in graph]


def grouping(edges, line, guesses, physical=None):
    trials, k, width, tree, shape = json.loads(line)
    if physical is not None:
        parse, receipts = physical
        _, code = json.loads(next(receipts))
        decoded = parse(code, len(edges))
        if decoded != shape:
            raise ValueError("address file disagrees with the list shape")
        shape = decoded
    names = sorted({v for edge in edges for v in edge})
    n = len(names)
    dense = [tuple(sorted(names.index(v) for v in e)) for e in edges]
    adj = [0]*n
    for x, y in dense:
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    t = separator.optimum(tuple(adj))
    bags, parents = [], []

    def visit(node, parent=None):
        if node is None:
            return 0
        bag, count, left, right = node
        i = len(bags)
        assert len(set(bag)) == len(bag) <= 4*k+1
        bags.append([names.index(v) for v in bag])
        parents.append(parent)
        assert (left is None) == (right is None)
        assert (count == 0) == (left is None)
        return count + visit(left, i) + visit(right, i)

    last = visit(tree)
    normalize(n, dense, bags, parents)
    assert 1 <= k <= t+1 and t <= width <= 4*k
    assert 0 <= last <= trials <= k*n*3**(3*k+1)
    assert (trials == last) == (k == 1)
    assert separator.measure(edges, shape) == width

    def unpack(q):
        return tuple(map(unpack, q)) if isinstance(q, list) else q

    guesses[k] += 1
    return SimpleNamespace(shape=unpack(shape), width=width)


def main():
    if len(sys.argv) == 1:
        for es in cases():
            print(" ".join(f"{x},{y}" for x, y in es))
        return
    output, *extra = sys.argv[1:]
    receipts = nullcontext(None)
    if extra:
        [path] = extra
        parse = run_path(str(Path(__file__).with_name("urm-address-audit.py")))["parse"]
        receipts = open(path)
    stats, guesses = Counter(), Counter()
    with receipts as raw, open(output) as source:
        physical = (parse, raw) if raw is not None else None
        for i, (es, line) in enumerate(zip(cases(), source, strict=True)):
            tree = grouping(es, line, guesses, physical)
            rows = [(x, y, int(i % 7 == 1 and j == 0), int((i+j) % 9 != 1),
                     (-2**100, 0, 1, 2**100, 0)[(i+j) % 5])
                    for j, (x, y) in enumerate(es)]
            packet["check"](rows, stats, tree)
    print("PASS Lean groups, all five-vertex graphs and five sparse-label inputs", dict(guesses))
    origin = "decoded physical addresses" if extra else "Lean shapes"
    print(f"PASS signed packet replies using {origin} against matching buckets", dict(stats))


if __name__ == "__main__":
    main()
