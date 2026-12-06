#!/usr/bin/env python3
"""Tiny exact replay: clique encoding and literal disjoint-star extension counts."""
from functools import lru_cache
from itertools import combinations, product
from math import factorial, prod


def clique_groups(classes, edges):
    t = len(classes)
    pairs = list(combinations(range(t), 2))
    slots = [(i, j) for i in range(t) for j in range(t) if i != j]
    cap = max(max(xs) for xs in classes)
    base = 2 * cap + 1
    place = {ij: base**p for p, ij in enumerate(slots)}
    groups = [[v * sum(place[i, j] for j in range(t) if i != j)
               for v in classes[i]] for i in range(t)]
    groups += [[(cap - u) * place[i, j] + (cap - v) * place[j, i]
                for u, v in edges[i, j]] for i, j in pairs]
    return groups, cap * sum(place.values())


def source_count(classes, edges):
    pairs = [(*ij, set(es)) for ij, es in edges.items()]
    return sum(all((pick[i], pick[j]) in es for i, j, es in pairs)
               for pick in product(*classes))


def target_count(groups, target):
    if not all(groups):
        return 0
    margin = 1 + sum(map(max, groups))
    score = len(groups) * margin + target
    predecessor = []
    costs = {}
    for values in groups:
        c = len(predecessor)
        predecessor.append(-1)
        for value in values:
            leaf = len(predecessor)
            predecessor.append(c)
            costs[c, leaf] = margin + value
    size = len(predecessor)
    full = (1 << size) - 1

    @lru_cache(None)
    def visit(done, last, remaining):
        if remaining < 0:
            return 0
        if done == full:
            return int(remaining == 0)
        return sum(visit(done | (1 << a), a, remaining - costs.get((last, a), 0))
                   for a, pred in enumerate(predecessor)
                   if not done >> a & 1 and (pred == -1 or done >> pred & 1))

    return visit(0, -1, score)


def run():
    limb_checks = stars = 0
    for t in (2, 3):
        classes = [range(1, 3)] * t
        edge_keys = [(i, j, u, v) for i, j in combinations(range(t), 2)
                     for u, v in product(classes[i], classes[j])]
        for bits in range(1 << len(edge_keys)):
            edges = {ij: [] for ij in combinations(range(t), 2)}
            for p, (i, j, u, v) in enumerate(edge_keys):
                if bits >> p & 1:
                    edges[i, j].append((u, v))
            groups, target = clique_groups(classes, edges)
            want = source_count(classes, edges)
            assert want == sum(sum(xs) == target for xs in product(*groups))
            limb_checks += 1
            if t == 2 or (t == 3 and bits % 29 == 0 and sum(map(len, groups)) <= 8):
                if all(groups):
                    sizes = list(map(len, groups))
                    multiplicity = factorial(sum(sizes)) // prod(sizes)
                    assert target_count(groups, target) == multiplicity * want
                else:
                    assert target_count(groups, target) == want == 0
                stars += 1
    print(f"{limb_checks:,} exact clique-encoding fixtures; {stars} literal disjoint-star counts")


if __name__ == "__main__":
    run()
