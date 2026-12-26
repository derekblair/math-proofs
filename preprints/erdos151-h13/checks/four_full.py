"""Exclude four blanks, 24 private vertices and 39 marks at 131 edges.

All six private groups have size four. Enumerate only the six larger
labels Z and the graph on Z. Use integer edge counts between groups
elsewhere. This check is independent of Lean.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from five_load import BITS, MARKS, profiles
from private_rows import compatible, distributions

Z = range(6)
PAIRS = tuple(combinations(MARKS, 2))


def representatives(sizes):
    # The slot and row bounds are those of §183. Equal keys certify an
    # explicit relabeling of the six marks and a permutation of Z.
    seen = set()
    for labels in profiles((4,)*6, sizes):
        key = min(tuple(sorted(sum(1 << p[a] for a in BITS[m]) for m in labels))
                  for p in permutations(MARKS))
        if key not in seen:
            seen.add(key)
            yield labels


def graphs(labels, weights):
    """Enumerate triangle-free subgraphs on disjoint labels."""
    edges = [(i, j) for i, j in combinations(Z, 2) if not labels[i] & labels[j]]
    for size in range(len(edges)+1):
        for graph in combinations(edges, size):
            adj = [set() for i in Z]
            for i, j in graph:
                adj[i].add(j)
                adj[j].add(i)
            if not any(adj[i] & adj[j] for i, j in graph):
                yield adj, sum(weights[i]*weights[j] for i, j in graph)


def contacts(weights, budget, available, start=0):
    """h[z] counts edges from z to the blanks. Each costs its weight in J."""
    if start == len(weights):
        yield ()
        return
    w = weights[start]
    for n in range(min(available, budget // w)+1):
        for tail in contacts(weights, budget-w*n, available-n, start+1):
            yield (n,) + tail


def check(sizes):
    weights = [s-1 for s in sizes]
    # One lost degree. Summing M_ab before that loss contributes H+J
    # plus the size-weighted degree sum minus the 131 original edges.
    constant = 24*8 + sum(s*(9-s) for s in sizes) - 131
    # The loss at a vertex labeled i costs i here, but lowers the
    # required M_ab by one in exactly 15-C(i) pairs.
    cost = [15*12 - (15-comb(6-i, 2)) + i - constant for i in range(5)]
    counts = Counter()
    maximum = 0
    for labels in representatives(sizes):
        counts['orbits'] += 1
        rows = [{i for i in Z if a in BITS[labels[i]]} for a in MARKS]
        orders = {(a, b): 38-8-len(rows[a] | rows[b]) for a, b in PAIRS}
        assert all(24 <= n <= 28 for n in orders.values())
        gain = sum(n == 28 for n in orders.values())
        for adj, weight in graphs(labels, weights):
            counts['graphs'] += 1
            maximum = max(maximum, weight)
            # J <= 4 rules out a lost degree on a blank or private vertex.
            assert weight+4 < min(cost[:2])+gain
            if weight+4 < min(cost)+gain:
                continue
            # Full groups forbid a repeated double. Two copies of a
            # triple leave cap four on its three groups together with
            # blanks missed by both. At least three blanks must meet
            # a copy, costing six in J.
            if len(set(labels)) < 6:
                assert all(labels.count(m) == 1 or len(BITS[m]) == 3 for m in labels)
                assert weight+4-6 < min(cost)+gain
                continue
            for v in Z:
                if sizes[v] == 4:  # The residual minimum degree is five.
                    continue
                degrees = [9-sizes[i]-(i == v) for i in Z]
                assert sum(degrees) + 28*8 == 262
                # Deleting the root, two marks and the union U of their
                # rows leaves 170 - 9|U| + [v in U] + M_ab edges. Use
                # the slope-nine floor, gaining one more at order 28.
                minima = {}
                for a, b in PAIRS:
                    m = 12 - (v in rows[a] | rows[b]) + (orders[a, b] == 28)
                    minima[a, b] = minima[b, a] = m
                for d in range(1, 5):
                    budget = weight+d-cost[sizes[v]]-gain
                    # The blanks have degree sum 32, with at least
                    # 24 contacts to the full groups and 2d internal.
                    for h in contacts(weights, budget, 8-2*d):
                        allowance = d-sum(weights[i]*h[i] for i in Z)
                        surplus = weight+allowance-cost[sizes[v]]-gain
                        assert surplus >= 0
                        assert surplus == (weight+allowance+constant-sizes[v]
                                           -sum(minima[pair] for pair in PAIRS))
                        counts['assignments'] += 1
                        for c in distributions((4,)*6, 32-2*d-sum(h)):
                            if compatible((4,)*6, labels, rows, adj, degrees, d, h, c, minima, surplus):
                                raise AssertionError((labels, adj, v, d, h, c, surplus))
    return counts['orbits'], counts['graphs'], maximum, counts['assignments']


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    expected = {(4, 3, 2, 2, 2, 2): (141, 4658, 12, 1),
                (3, 3, 3, 2, 2, 2): (174, 5499, 14, 1092)}
    print('label sizes, orbits, positive graphs, maximum H, assignments')
    for pattern in combinations_with_replacement((4, 3, 2), 6):
        if sum(pattern) == 39-24:
            counts = check(pattern)
            print(pattern, *counts, flush=True)
            assert counts == expected.pop(pattern)
    assert not expected
    print('no compatible private-group rows at (4,24,39)')
